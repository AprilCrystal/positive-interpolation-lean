import PositiveInterpolation.Lattice
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The lower estimate in Remark 6.12. Negative cosine mass has to
come from the two tails. The test function is fixed for all 0 < δ ≤ 1. -/
noncomputable section
namespace PositiveInterpolation.Window
open Strip MeasureTheory Real Set
open scoped ContDiff

variable {a B δ K : ℝ} {v : ℝ → ℝ}

theorem cosine_integral (hv : Fast (asC v) B K) (δ : ℝ) :
    Integrable (fun x => cos (δ*x) * v x) ∧
    (transform (asC v) (node δ)).re = ∫ x, cos (δ*x) * v x := by
  have h := hv.int (z := node δ) (by simpa using hv.rate)
  have he : (fun x => RCLike.re (coeff (asC v) (node δ) x)) =
      (fun x => cos (δ*x) * v x) := by
    funext x
    change (coeff (asC v) (node δ) x).re = _
    simp [coeff,asC,Complex.exp_re,node]
  rw [← he]
  exact ⟨h.re,(integral_re h).symm⟩

/-- Any nonnegative function whose transform has real part at most -1
at iδ has to pay this much in its exponential envelope. -/
theorem lower_envelope (hv : Fast (asC v) B K) (hp : ∀ x, 0 ≤ v x)
    (hδ : 0 < δ) (he : (transform (asC v) (node δ)).re ≤ -1) :
    B/2 * exp (B*π/(2*δ)) ≤ K := by
  let s := π/2/δ
  have hs : 0 < s := by unfold s; positivity
  have hb := hv.rate
  let l := (Iic (-s)).indicator (fun x => exp (B*x))
  let r := (Ioi s).indicator (fun x => exp (-B*x))
  have hl : Integrable l :=
    (integrableOn_exp_mul_Iic hb (-s)).integrable_indicator measurableSet_Iic
  have hr : Integrable r :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hb) s).integrable_indicator measurableSet_Ioi
  obtain ⟨hi,hc⟩ := cosine_integral hv δ
  have bound (x : ℝ) : -(cos (δ*x) * v x) ≤ K * (l x+r x) := by
    have hx : v x ≤ K * exp (-(B*|x|)) := by
      simpa [asC,abs_of_nonneg (hp x)] using hv.bound x
    have hw : -(cos (δ*x) * v x) ≤ K * exp (-(B*|x|)) := by
      nlinarith [mul_le_mul_of_nonneg_right (neg_one_le_cos (δ*x)) (hp x)]
    by_cases h : x ≤ -s
    · rw [abs_of_nonpos (by linarith : x ≤ 0)] at hw
      unfold l r
      rw [indicator_of_mem (show x ∈ Iic (-s) from h),
        indicator_of_notMem (show x ∉ Ioi s from not_lt.mpr (show x ≤ s by linarith)),add_zero]
      simpa using hw
    by_cases h' : s < x
    · rw [abs_of_pos (hs.trans h')] at hw
      simp only [l,r,indicator_of_notMem (show x ∉ Iic (-s) from h),
        indicator_of_mem (show x ∈ Ioi s from h'),zero_add,neg_mul]
      exact hw
    have hy := (le_div_iff₀ hδ).mp (le_of_not_gt h' : x ≤ π/2/δ)
    have hy' := (le_div_iff₀ hδ).mp (show -x ≤ π/2/δ by change -x ≤ s; linarith)
    have hn := cos_nonneg_of_neg_pi_div_two_le_of_le (x := δ*x) (by linarith) (by linarith)
    simp only [l,r,indicator_of_notMem (show x ∉ Iic (-s) from h),
      indicator_of_notMem (show x ∉ Ioi s from h'),add_zero,mul_zero]
    exact neg_nonpos.mpr (mul_nonneg hn (hp x))
  have ht : 1 ≤ K * (exp (-(B*s))/B + exp (-(B*s))/B) := by
    have hm := integral_mono hi.neg ((hl.add hr).const_mul K) bound
    simp only [Pi.neg_apply,Pi.add_apply] at hm
    rw [integral_neg,← hc,integral_const_mul,integral_add hl hr] at hm
    unfold l r at hm
    rw [integral_indicator measurableSet_Iic,integral_indicator measurableSet_Ioi,
      integral_exp_mul_Iic hb,integral_exp_mul_Ioi (neg_neg_of_pos hb),
      neg_div_neg_eq,mul_neg,neg_mul] at hm
    linarith
  rw [exp_neg] at ht
  rw [show B*π/(2*δ) = B*s by unfold s; ring]
  have hpos := exp_pos (B*s)
  field_simp at ht
  linarith

/-- A compactly supported smooth function is a legitimate input for
every rate. Taking all labels equal also covers the singleton case. -/
theorem compact_decays {J : Type*} (ha : 0 < a) (hc : HasCompactSupport v)
    (hd : ContDiff ℝ ∞ v) : Decays a (fun _ : J => v) := by
  have h (i : ℕ) : HasCompactSupport (iteratedDeriv i v) ∧
      ContDiff ℝ ∞ (iteratedDeriv i v) := by
    induction i with
    | zero => simpa using And.intro hc hd
    | succ i ih =>
      rw [iteratedDeriv_succ]
      exact ⟨ih.1.deriv,(contDiff_infty_iff_deriv.mp ih.2).2⟩
  have hb (i : ℕ) : ∃ K : ℝ, ∀ x, exp (a*|x|) * ‖iteratedDeriv i v x‖ ≤ K := by
    have hu := (h i).1.mul_left (f := fun x => exp (a*|x|))
    obtain ⟨K,hK⟩ := hu.exists_bound_of_continuous ((by fun_prop : Continuous
      (fun x => exp (a*|x|))).mul (h i).2.continuous)
    refine ⟨K,fun x => ?_⟩
    simpa [norm_mul,abs_of_pos] using hK x
  choose K hK using hb
  refine (decays_of_bounds ha (fun _ => hd) (env_pos K) ?_).1
  intro t j i hi x
  apply ((hK i x).trans (le_abs_self _)).trans
  exact Finset.single_le_sum (f := fun i => |K i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

namespace Example

def negativeBump (_ : Unit) (x : ℝ) := -2 * bump.normed volume x

theorem negative_decay (ha : 0 < a) : Decays a negativeBump :=
  compact_decays ha ((bump.hasCompactSupport_normed (μ := volume)).mul_left (f := fun _ => -2))
    (contDiff_const.mul (bump.contDiff_normed (n := ⊤)))

theorem negative_value (hδ : 0 < δ) (h₁ : δ ≤ 1) :
    (transform (asC (negativeBump ())) (node δ)).re ≤ -1 := by
  obtain ⟨hi,he⟩ := cosine_integral ((negative_decay hδ).fast ()) δ
  rw [he]
  apply le_trans _ (show (∫ x, -(bump.normed volume x)) ≤ -1 by
    rw [integral_neg,bump.integral_normed])
  apply integral_mono hi (bump.integrable_normed.neg)
  intro x
  by_cases hx : bump.normed volume x = 0
  · simp [negativeBump,hx]
  have hm : x ∈ Function.support (bump.normed volume) := hx
  rw [bump.support_normed_eq,Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at hm
  have he : |δ*x| ≤ 1 := by
    rw [abs_mul,abs_of_pos hδ]
    exact mul_le_one₀ h₁ (abs_nonneg _) (show |x| < 1 from hm).le
  have hcos : 1/2 ≤ cos (δ*x) := by
    have hsq : (δ*x)^2 ≤ 1 := by nlinarith [(abs_le.mp he).1,(abs_le.mp he).2]
    linarith [one_sub_sq_div_two_le_cos (x := δ*x)]
  change cos (δ*x) * (-2 * bump.normed volume x) ≤ -(bump.normed volume x)
  nlinarith [mul_le_mul_of_nonneg_right hcos (bump.nonneg_normed (μ := volume) x)]

def twoNodes (δ : ℝ) (x : ℝ) := if |x| = δ then 1 else 0

theorem two_nodes (hδ : 0 < δ) : Nodes (twoNodes δ) 4 δ := by
  have hd : Census (twoNodes δ) 4 := by
    have h := two_per_cell (show 0 < 1 by decide) (fun x => |x| = δ)
      (fun x => by simp) (fun _ => ⟨δ,-δ,fun x _ _ hx => by
        change |x| = δ at hx
        rcases abs_choice x with h|h <;> rw [h] at hx <;> simp [← hx]⟩)
    simpa [twoNodes] using h
  apply hd.with_gap hδ
  intro x hx hm
  by_contra! h
  exact hm (if_neg (by rw [abs_of_pos hx]; exact h.ne))

/-- Remark 6.12 for a fixed smooth test function, fixed D = 4, and the
two simple nodes ±δ. Even interpolation at the positive node alone forces
the displayed lower bound, with no support restriction on P. -/
theorem lower64 (hδ : 0 < δ) (h₁ : δ ≤ 1)
    {P : Unit → ℝ → ℝ} (hd : Decays B P) (hp : ∀ t x, 0 ≤ P t x)
    (he : transform (asC (P ())) (node δ) = transform (asC (negativeBump ())) (node δ)) :
    B/2 * exp (B*π/(2*δ)) ≤ seminorm B P 0 :=
  lower_envelope (hd.fast ()) (hp ()) hδ (by rw [he]; exact negative_value hδ h₁)

/-- Specialize Theorem 6.4 to the very same test family. This provides
an actual interpolant for both nodes, between the two exponential bounds.
The input, the derivative order and both prefactors are fixed as δ varies. -/
theorem two_sided64 (ha : 0 < a) (hb : a < B) (hδ : 0 < δ) (h₁ : δ ≤ 1) :
    ∃ P : Unit → ℝ → ℝ, Decays B P ∧ (∀ t x, 0 ≤ P t x) ∧
      (∀ γ : ℝ, |γ| = δ →
        transform (asC (P ())) (node γ) = transform (asC (negativeBump ())) (node γ)) ∧
      B/2 * exp (B*π/(2*δ)) ≤ seminorm B P 0 ∧
      seminorm B P 0 ≤ constant64 a B 1 4 0 * exp (growth a B 1 4 / δ) *
        seminorm a negativeBump (loss64 a B 1 4) := by
  have hr : roomAt univ 1 0 :=
    fun L hL => ⟨0,by simpa using (show 0 ≤ L by linarith),subset_univ _⟩
  obtain ⟨P,c,hd,hp,_,hj,he⟩ :=
    theorem64 (two_nodes hδ) ha hb le_rfl isClosed_univ hr (negative_decay ha)
  have hmatch (γ : ℝ) (hγ : |γ| = δ) :
      transform (asC (P ())) (node γ) = transform (asC (negativeBump ())) (node γ) := by
    have hn := abs_pos.mp (hγ.symm ▸ hδ : 0 < |γ|)
    have hg := hj () γ 0 (by simp [twoNodes,hγ])
    simpa [hn,sub_eq_zero] using hg
  exact ⟨P,hd,hp,hmatch,lower64 hδ h₁ hd hp (hmatch δ (abs_of_pos hδ)),by simpa using he 0⟩

end Example
end PositiveInterpolation.Window
