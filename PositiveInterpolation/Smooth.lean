import PositiveInterpolation.Limit
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
namespace PositiveInterpolation
open MeasureTheory Real Set Filter Topology
open scoped ContDiff

variable {b B : ℝ} {h : ℕ → ℝ}

theorem decay_int (hb : 0 < b) : Integrable (fun x : ℝ => exp (-(b*|x|))) := by
  rw [← integrableOn_univ, ← (show Iic (0 : ℝ) ∪ Ioi 0 = univ from Iic_union_Ioi)]
  apply IntegrableOn.union
  · apply (integrableOn_exp_mul_Iic hb 0).congr_fun _ measurableSet_Iic
    intro x hx
    simp [abs_of_nonpos (mem_Iic.mp hx)]
  · apply (integrableOn_exp_mul_Ioi (neg_neg_of_pos hb) 0).congr_fun _ measurableSet_Ioi
    intro x hx
    simp [abs_of_pos (mem_Ioi.mp hx)]

theorem stage_cont (b : ℝ) (h : ℕ → ℝ) (n : ℕ) : Continuous (stage b h n) := by
  induction n generalizing h with
  | zero =>
    unfold stage seed
    exact continuous_const.div (by fun_prop) (fun x => (cosh_pos _).ne')
  | succ n ih =>
    rw [stage]
    unfold step
    specialize ih (fun k => h (k+1))
    fun_prop

theorem env_int (hb : 0 < b) (hc : ∀ n, budget b h n ≤ B) : Integrable (envelope b h) := by
  apply ((decay_int hb).const_mul (2 * exp B)).mono'
  · exact (Measurable.iSup (fun n => (stage_cont b h n).measurable)).aestronglyMeasurable
  · filter_upwards with x
    obtain ⟨l,u⟩ := envelope_bounds hb.le hc x
    rw [Real.norm_eq_abs, abs_of_pos ((exp_pos _).trans_le l)]
    exact u

def bump : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
def kernel (b : ℝ) (t : ℝ) := exp b * bump.normed volume t
def conv (g f : ℝ → ℝ) := convolution g f (ContinuousLinearMap.mul ℝ ℝ) volume
def q (b : ℝ) (h : ℕ → ℝ) := conv (kernel b) (envelope b h)

theorem kc (b : ℝ) : HasCompactSupport (kernel b) :=
  (bump.hasCompactSupport_normed (μ := volume)).mul_left (f := fun _ => exp b)

theorem kd (b : ℝ) : ContDiff ℝ ∞ (kernel b) :=
  contDiff_const.mul (bump.contDiff_normed (n := ⊤))

theorem smooth (hb : 0 < b) (hc : ∀ n, budget b h n ≤ B) : ContDiff ℝ ∞ (q b h) :=
  (kc b).contDiff_convolution_left _ (kd b) (env_int hb hc).locallyIntegrable

theorem conv_int {g f : ℝ → ℝ} (hg : HasCompactSupport g) (cg : Continuous g)
    (hf : Integrable f) (x : ℝ) : Integrable (fun t => g t * f (x-t)) :=
  hg.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) cg hf.locallyIntegrable x

theorem lower (hb : 0 < b) (hc : ∀ n, budget b h n ≤ B) (x : ℝ) :
    exp (-(b*|x|)) ≤ q b h x := by
  unfold q conv
  rw [convolution_mul]
  have he : exp (-(b*|x|)) = ∫ t, exp (-(b*|x|)) * bump.normed volume t := by
    rw [integral_const_mul, bump.integral_normed, mul_one]
  rw [he]
  apply integral_mono (bump.integrable_normed.const_mul _)
    (conv_int (kc b) (kd b).continuous (env_int hb hc) x)
  intro t
  unfold kernel
  by_cases ht : bump.normed volume t = 0
  · simp [ht]
  have hm : t ∈ Function.support (bump.normed volume) := ht
  rw [bump.support_normed_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hm
  change |t| < 1 at hm
  dsimp only
  rw [mul_right_comm (exp b)]
  apply mul_le_mul_of_nonneg_right _ (bump.nonneg_normed _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (envelope_bounds hb.le hc (x-t)).1 (exp_pos b).le)
  rw [← exp_add, exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left (abs_sub x t) hb.le]

theorem kernel_derivs (b : ℝ) (j : ℕ) :
    HasCompactSupport (iteratedDeriv j (kernel b)) ∧ ContDiff ℝ ∞ (iteratedDeriv j (kernel b)) := by
  induction j with
  | zero => simpa using And.intro (kc b) (kd b)
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact ⟨ih.1.deriv, (contDiff_infty_iff_deriv.mp ih.2).2⟩

theorem q_deriv (hb : 0 < b) (hc : ∀ n, budget b h n ≤ B) (j : ℕ) :
    iteratedDeriv j (q b h) = conv (iteratedDeriv j (kernel b)) (envelope b h) := by
  induction j with
  | zero => simp [q]
  | succ j ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext x
    obtain ⟨k,d⟩ := kernel_derivs b j
    exact (k.hasDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
      (d.of_le (by simp)) (env_int hb hc).locallyIntegrable x).deriv

def factor (b : ℝ) (j : ℕ) := ∫ t, |iteratedDeriv j (kernel b) t| * exp (b*|t|)

theorem deriv_bound (hb : 0 < b) (hc : ∀ n, budget b h n ≤ B) (j : ℕ) (x : ℝ) :
    |iteratedDeriv j (q b h) x| ≤ factor b j * (2 * exp B * exp (-(b*|x|))) := by
  rw [q_deriv hb hc]
  generalize hg : iteratedDeriv j (kernel b) = g
  obtain ⟨k,d⟩ := kernel_derivs b j
  rw [hg] at k d
  unfold conv factor
  rw [convolution_mul, hg, ← integral_mul_const, ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have wi : Integrable (fun t => |g t| * exp (b*|t|)) := by
    apply Continuous.integrable_of_hasCompactSupport (d.continuous.abs.mul (by fun_prop))
    exact k.abs.mul_right
  apply integral_mono (conv_int k d.continuous (env_int hb hc) x).norm (wi.mul_const _)
  intro t
  dsimp only
  obtain ⟨l,u⟩ := envelope_bounds hb.le hc (x-t)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos ((exp_pos _).trans_le l), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply u.trans
  rw [mul_left_comm (exp _), ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  have ht : |x| ≤ |x-t| + |t| := by simpa using abs_add_le (x-t) t
  nlinarith [mul_le_mul_of_nonneg_left ht hb.le]

theorem q_step (hb : 0 < b) (hc : ∀ n, budget b h n ≤ B) :
    q b h = step b (h 0) (q b (fun k => h (k+1))) := by
  funext x
  let f := envelope b (fun k => h (k+1))
  have hi := conv_int (kc b) (kd b).continuous (env_int hb (tail_budget hc))
  unfold q conv
  rw [envelope_step hc]
  unfold step
  rw [convolution_mul, convolution_mul, convolution_mul, ← integral_add (hi _) (hi _),
    ← integral_const_mul, ← integral_div]
  apply integral_congr_ae
  filter_upwards with t
  rw [show x-t+h 0 = x+h 0-t by ring, show x-t-h 0 = x-h 0-t by ring]
  ring

end PositiveInterpolation
