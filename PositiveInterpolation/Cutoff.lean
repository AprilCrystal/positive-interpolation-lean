import PositiveInterpolation.Scales
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries

noncomputable section
namespace PositiveInterpolation.Window
open Real Filter Topology
open scoped ContDiff

def base : ContDiffBump (0:ℝ) := ⟨1/4,1/2, by norm_num, by norm_num⟩
def cut (L u x : ℝ) := base (L⁻¹ * (x-u))
theorem cut_smooth (L u : ℝ) : ContDiff ℝ ∞ (cut L u) :=
  base.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

theorem cut_zero {L u x : ℝ} (hL : 1 ≤ L) (hx : L/2 ≤ |x-u|) : cut L u x = 0 := by
  apply base.zero_of_le_dist
  rw [Real.dist_eq, sub_zero, abs_mul, abs_inv, abs_of_pos (by linarith : 0 < L),
    le_inv_mul_iff₀ (by linarith : 0 < L)]
  change L*(1/2) ≤ _
  linarith

theorem cut_one {L u x : ℝ} (hL : 1 ≤ L) (hx : |x-u| < L/4) :
    cut L u =ᶠ[𝓝 x] 1 := by
  have h : Continuous (fun y => |y-u|) := by fun_prop
  filter_upwards [(isOpen_lt h continuous_const).mem_nhds hx] with y hy
  apply base.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_mul, abs_inv,
    abs_of_pos (by linarith : 0 < L), inv_mul_le_iff₀ (by linarith : 0 < L)]
  change |y-u| < L/4 at hy
  change _ ≤ L*(1/4)
  linarith

theorem cut_bounds : ∃ T : ℕ → ℝ, (∀ j, 0 ≤ T j) ∧
    ∀ (j : ℕ) (L u x : ℝ), 1 ≤ L → ‖iteratedDeriv j (cut L u) x‖ ≤ T j := by
  have h (j : ℕ) : HasCompactSupport (iteratedDeriv j base) := by
    induction j with
    | zero => simpa using base.hasCompactSupport
    | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv
  choose T ht using fun j => (h j).exists_bound_of_continuous
    ((show ContDiff ℝ ∞ base from base.contDiff).continuous_iteratedDeriv j (by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤)))
  refine ⟨T, fun j => (norm_nonneg _).trans (ht j 0), ?_⟩
  intro j L u x hL
  have h0 : 0 < L := by linarith
  have hc : ContDiff ℝ j base := base.contDiff (n := j)
  change ‖iteratedDeriv j (fun y => base (L⁻¹ * (y-u))) x‖ ≤ _
  rw [show (fun y => base (L⁻¹ * (y-u))) =
    (fun y => (fun z => base (L⁻¹*z)) (y+ -u)) by rfl,
    iteratedDeriv_comp_add_const j (fun z => base (L⁻¹*z)) (-u), iteratedDeriv_comp_const_mul hc, norm_mul, norm_pow,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h0)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (inv_nonneg.mpr h0.le)
    (inv_le_one_of_one_le₀ hL))).trans (ht _ _)

def leib (T D : ℕ → ℝ) (j : ℕ) :=
  ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * T i * D (j-i)

theorem cut_product {p : ℝ → ℝ} {T D : ℕ → ℝ} {W L u x : ℝ} {n : ℤ}
    (hp : ContDiff ℝ ∞ p) (hT : ∀ i, 0 ≤ T i) (hD : ∀ i, 0 ≤ D i)
    (ht : ∀ i, ‖iteratedDeriv i (cut L u) x‖ ≤ T i)
    (hd : ∀ i, ‖iteratedDeriv i p x‖ ≤ D i * r n ^ i * W)
    (hw : 0 ≤ W) (j : ℕ) :
    ‖iteratedDeriv j (cut L u * p) x‖ ≤ leib T D j * r n ^ j * W := by
  have h := norm_iteratedFDeriv_mul_le (cut_smooth L u) hp x (n := j) (by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤))
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  apply h.trans
  unfold leib
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have hr := r_one n
  have hp' := rp n
  have h1 := hT i
  have h2 := hD (j-i)
  calc
    _ ≤ (j.choose i : ℝ) * T i * (D (j-i) * r n ^ (j-i) * W) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (ht _) (by positivity)) (hd _)
        (norm_nonneg _) (by positivity)
    _ = (j.choose i : ℝ) * T i * D (j-i) * r n ^ (j-i) * W := by ring
    _ ≤ _ := by gcongr <;> first | assumption | omega

end PositiveInterpolation.Window
