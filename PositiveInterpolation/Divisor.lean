import PositiveInterpolation.Product
import Mathlib.Analysis.Complex.Liouville

noncomputable section
namespace PositiveInterpolation.Window.Paired
open Strip Filter Topology Metric

variable {b D : ℝ} {m : ℝ → ℕ} {z : ℂ} (hb : 0 < b)
include hb

theorem node_wide (γ : ℝ) : node γ ∈ wide b :=
  widen hb (by rw [node_re,abs_zero]; linarith)

theorem atom_ne (hz : z ∈ wide b) {x} (hn : z ≠ node x) : atom b x z ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr hn) (denom_ne hb hz x)

theorem pair_ne (hz : z ∈ wide b) {x} (hp : z ≠ node x) (hn : z ≠ node (-x)) :
    pair b x z ≠ 0 := by
  unfold pair
  split
  · exact one_ne_zero
  split
  · next h => subst x; exact atom_ne hb hz hp
  · exact mul_ne_zero (atom_ne hb hz hp) (atom_ne hb hz hn)

theorem atom_order (γ : ℝ) : analyticOrderAt (atom b γ) (node γ) = 1 := by
  have hz := node_wide hb γ
  have ht := (atom_diff hb γ).analyticAt ((wide_open b).mem_nhds hz)
  rw [← ENat.coe_one, ht.analyticOrderAt_eq_natCast]
  have h : AnalyticAt ℂ (denom b γ) (node γ) := by unfold denom; fun_prop
  refine ⟨(denom b γ)⁻¹,h.inv (denom_ne hb hz γ),inv_ne_zero (denom_ne hb hz γ),?_⟩
  exact Eventually.of_forall fun w => by simp [atom,div_eq_mul_inv]

theorem pair_order (γ : ℝ) : analyticOrderAt (pair b |γ|) (node γ) = 1 := by
  have hz := node_wide hb γ
  have ha (x) := (atom_diff hb x).analyticAt ((wide_open b).mem_nhds hz)
  have he (h : γ ≠ 0) : analyticOrderAt (atom b (-γ)) (node γ) = 0 := by
    apply analyticOrderAt_eq_zero.mpr
    right
    apply atom_ne hb hz
    intro e
    have hn := congrArg Complex.im e
    rw [node_im,node_im] at hn
    apply h; linarith
  rw [pair,if_neg (not_lt.mpr (abs_nonneg _))]
  rcases lt_trichotomy γ 0 with h|h|h
  · rw [if_neg (abs_pos.mpr h.ne).ne',abs_of_neg h,neg_neg,analyticOrderAt_mul (ha _) (ha _),
      atom_order hb,he h.ne,zero_add]
  · subst γ; simp [atom_order hb]
  · rw [if_neg (abs_pos.mpr h.ne').ne',abs_of_pos h,analyticOrderAt_mul (ha _) (ha _),
      atom_order hb,he h.ne',add_zero]

/-- Removing the pair at |γ| removes every factor vanishing at iγ. -/
theorem residual_ne (hm : FiniteMass m) (γ : ℝ) :
    product (omitPair m |γ|) b (node γ) ≠ 0 := by
  apply nonzero hb (hm.omit _) (node_wide hb γ)
  intro x
  by_cases hx : x = |γ|
  · simp [piece,omitPair,hx]
  by_cases hneg : x < 0
  · simp [piece,pair,hneg]
  have he : |x| = x := abs_of_nonneg (not_lt.mp hneg)
  rw [piece,Pi.pow_apply]
  apply pow_ne_zero
  apply pair_ne hb (node_wide hb γ)
  · intro e
    have h := congrArg Complex.im e
    rw [node_im,node_im] at h
    exact hx (by rw [h,he])
  · intro e
    have h := congrArg Complex.im e
    rw [node_im,node_im] at h
    exact hx (by rw [h,abs_neg,he])

variable (d : Census m D)
include d

theorem exact_order (γ : ℝ) : analyticOrderAt (product m b) (node γ) = m γ := by
  have hm : FiniteMass m := weight_summable d 0
  have hn := (wide_open b).mem_nhds (node_wide hb γ)
  have he : product m b =ᶠ[𝓝 (node γ)] piece m b |γ| * product (omitPair m |γ|) b := by
    filter_upwards [hn] with z hz using extract hb hm hz _
  have hu := (piece_diff (m := m) hb |γ|).analyticAt hn
  have hr := (regular hb (hm.omit |γ|)).analyticAt hn
  have hp := (pair_diff hb |γ|).analyticAt hn
  have heven : m |γ| = m γ := by rcases abs_choice γ with h|h <;> simp [h,d.symm]
  rw [analyticOrderAt_congr he, analyticOrderAt_mul hu hr,
    analyticOrderAt_eq_zero.mpr (Or.inr (residual_ne hb hm γ)),add_zero,
    piece,analyticOrderAt_pow hp,pair_order hb,heven,nsmul_eq_mul,mul_one]

theorem zeros_iff (hz : z ∈ wide b) :
    product m b z = 0 ↔ ∃ γ, 0 < m γ ∧ z = node γ := by
  have hm : FiniteMass m := weight_summable d 0
  constructor
  · intro h
    by_cases hi : ∃ γ, z = node γ
    · obtain ⟨γ,rfl⟩ := hi
      have hp := analyticOrderAt_ne_zero.mpr
        ⟨(regular hb hm).analyticAt ((wide_open b).mem_nhds hz),h⟩
      rw [exact_order hb d] at hp
      exact ⟨γ,Nat.pos_of_ne_zero (by exact_mod_cast hp),rfl⟩
    · exact False.elim (nonzero hb hm hz (fun x => by
        rw [piece,Pi.pow_apply]
        exact pow_ne_zero _ (pair_ne hb hz (fun e => hi ⟨x,e⟩) (fun e => hi ⟨-x,e⟩))) h)
  · rintro ⟨γ,hγ,rfl⟩
    apply apply_eq_zero_of_analyticOrderAt_ne_zero
    rw [exact_order hb d]
    exact_mod_cast hγ.ne'

/-- Radius one is available on the whole closed strip of half-width b.
This bound involves neither M nor any separation between nodes. -/
theorem derivative (hz : |z.re| ≤ b) : ‖deriv (product m b) z‖ ≤ 1 := by
  have hm : FiniteMass m := weight_summable d 0
  have hs : closedBall z 1 ⊆ wide b := by
    intro w hw
    have he := Complex.abs_re_le_norm (w-z)
    rw [Complex.sub_re] at he
    rw [mem_closedBall,dist_eq_norm] at hw
    apply widen hb
    linarith [abs_sub_abs_le_abs_sub w.re z.re]
  have h := (regular hb hm).mono hs
  have hd : DiffContOnCl ℂ (product m b) (ball z 1) :=
    ⟨h.mono ball_subset_closedBall,h.continuousOn.mono closure_ball_subset_closedBall⟩
  simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
    hd (fun w hw => bounded hb hm (hs (sphere_subset_closedBall hw)))

/-- Formula (6.5), with the exact divisor and convergence even on
compact sets meeting the boundary of the strip of half-width b+1. -/
theorem formula65 :
    HasProdLocallyUniformlyOn (piece m b) (product m b) (wide b) ∧
    (∀ z : ℂ, |z.re| ≤ b+1 →
      AnalyticAt ℂ (product m b) z ∧ ‖product m b z‖ ≤ 1 ∧
      (product m b z = 0 ↔ ∃ γ, 0 < m γ ∧ z = node γ)) ∧
    (∀ γ, analyticOrderAt (product m b) (node γ) = m γ) ∧
    ∀ z : ℂ, |z.re| ≤ b → ‖deriv (product m b) z‖ ≤ 1 := by
  have hm : FiniteMass m := weight_summable d 0
  refine ⟨uniform hb hm,fun z hz => ?_,exact_order hb d,fun _ hz => derivative hb d hz⟩
  have hw := widen hb hz
  exact ⟨(regular hb hm).analyticAt ((wide_open b).mem_nhds hw),bounded hb hm hw,zeros_iff hb d hw⟩

end PositiveInterpolation.Window.Paired
