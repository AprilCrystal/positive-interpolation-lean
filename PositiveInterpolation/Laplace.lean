import PositiveInterpolation.Smooth
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Order

noncomputable section
namespace PositiveInterpolation
open MeasureTheory Real Filter Topology

def weight (f : ℝ → ℝ) (z : ℂ) (x : ℝ) := Complex.exp (z*x) * f x
def lap (f : ℝ → ℝ) (z : ℂ) := ∫ x, weight f z x
variable {b B : ℝ} {h : ℕ → ℝ} {z : ℂ}

def size (b B : ℝ) := |factor b 0| * (2 * exp B)

theorem weighted (hb : 0 < b) (hc : ∀ n, budget b h n ≤ B) (z : ℂ) (x : ℝ) :
    ‖weight (q b h) z x‖ ≤ size b B * exp (-((b-|z.re|)*|x|)) := by
  have hu := deriv_bound hb hc 0 x
  rw [iteratedDeriv_zero] at hu
  unfold weight size
  rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ exp (|z.re| * |x|) * (|factor b 0| * (2 * exp B * exp (-(b*|x|)))) :=
      mul_le_mul (exp_le_exp.mpr (by rw [← abs_mul]; exact le_abs_self _))
        (hu.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
        (abs_nonneg _) (exp_pos _).le
    _ = _ := by rw [show -((b-|z.re|)*|x|) = |z.re| *|x| + -(b*|x|) by ring, exp_add]; ring

theorem weight_cont (hb : 0 < b) (hc : ∀ n, budget b h n ≤ B) (z : ℂ) :
    Continuous (weight (q b h) z) := by
  have hq := (smooth hb hc).continuous
  unfold weight
  fun_prop

theorem weight_int (hb : 0 < b) (hc : ∀ n, budget b h n ≤ B) (hz : |z.re| < b) :
    Integrable (weight (q b h) z) :=
  ((decay_int (sub_pos.mpr hz)).const_mul (size b B)).mono'
    (weight_cont hb hc z).aestronglyMeasurable (Eventually.of_forall (weighted hb hc z))

theorem lap_diff (hb : 0 < b) (hc : ∀ n, budget b h n ≤ B) (hz : |z.re| < b) :
    DifferentiableAt ℂ (lap (q b h)) z := by
  let r := (b-|z.re|)/3
  have hr : 0 < r := by unfold r; linarith
  let D := fun (w : ℂ) (x : ℝ) => weight (q b h) w x * x
  have bd : ∀ᵐ x : ℝ, ∀ w ∈ Metric.ball z r,
      ‖D w x‖ ≤ (size b B / r) * exp (-(r*|x|)) := by
    filter_upwards with x
    intro w hw
    have hwr : |w.re| ≤ b - 2*r := by
      have a := Complex.abs_re_le_norm (w-z)
      rw [Complex.sub_re] at a
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have t := abs_sub_abs_le_abs_sub w.re z.re
      unfold r at *
      linarith
    unfold D
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hn : 0 ≤ size b B := by unfold size; positivity
    have hx : |x| ≤ exp (r*|x|) / r := by
      rw [le_div_iff₀ hr]
      linarith [add_one_le_exp (r*|x|)]
    calc
      _ ≤ size b B * exp (-((b-|w.re|)*|x|)) * (exp (r*|x|) / r) :=
        mul_le_mul (weighted hb hc w x) hx (abs_nonneg _) (by positivity)
      _ = (size b B / r) * exp (-((b-|w.re|)*|x|) + r*|x|) := by rw [exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
        nlinarith [mul_le_mul_of_nonneg_right hwr (abs_nonneg x)])) (by positivity)
  have hd : ∀ᵐ x : ℝ, ∀ w ∈ Metric.ball z r,
      HasDerivAt (fun y => weight (q b h) y x) (D w x) w := by
    filter_upwards with x
    intro w _
    have a := (((hasDerivAt_id' w).mul_const (x : ℂ)).cexp).mul_const (q b h x : ℂ)
    unfold D weight
    convert a using 1
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := weight (q b h)) (F' := D) hr
    (Eventually.of_forall fun w => (weight_cont hb hc w).aestronglyMeasurable)
    (weight_int hb hc hz)
    ((weight_cont hb hc z).mul Complex.continuous_ofReal).aestronglyMeasurable
    bd ((decay_int hr).const_mul _) hd).2.differentiableAt

theorem lap_analytic (hb : 0 < b) (hc : ∀ n, budget b h n ≤ B) (hz : |z.re| < b) :
    AnalyticAt ℂ (lap (q b h)) z := by
  have hd : DifferentiableOn ℂ (lap (q b h)) {w : ℂ | |w.re| < b} :=
    fun _ hw => (lap_diff hb hc hw).differentiableWithinAt
  exact hd.analyticAt ((isOpen_lt Complex.continuous_re.abs continuous_const).mem_nhds hz)

def mult (b a : ℝ) (z : ℂ) := (cosh (b*a) : ℂ) * Complex.cosh (z*a)

theorem lap_step {f : ℝ → ℝ} (hi : Integrable (weight f z)) (a : ℝ) :
    lap (step b a f) z = mult b a z * lap f z := by
  let F := weight f z
  have eq : weight (step b a f) z = fun x =>
      (cosh (b*a) : ℂ) / 2 *
      (Complex.exp (-(z*a)) * F (x+a) + Complex.exp (z*a) * F (x-a)) := by
    funext x
    unfold F weight step
    push_cast
    rw [← mul_assoc (Complex.exp _) (Complex.exp _) _, ← Complex.exp_add,
        ← mul_assoc (Complex.exp (z*a)) (Complex.exp _) _, ← Complex.exp_add,
        show -(z*(a : ℂ))+z*((x : ℂ)+a) = z*x by ring,
        show z*(a : ℂ)+z*((x : ℂ)-a) = z*x by ring]
    ring
  unfold lap
  rw [eq, integral_const_mul, integral_add ((hi.comp_add_right a).const_mul _)
    ((hi.comp_sub_right a).const_mul _), integral_const_mul, integral_const_mul,
    integral_add_right_eq_self, integral_sub_right_eq_self]
  unfold mult Complex.cosh
  ring

theorem mult_zero {γ : ℝ} (hγ : γ ≠ 0) :
    mult b (π / (2*|γ|)) (γ * Complex.I) = 0 := by
  unfold mult
  rw [mul_right_comm (γ : ℂ) Complex.I, Complex.cosh_mul_I, ← Complex.ofReal_mul,
    ← Complex.ofReal_cos]
  have e : |γ * (π / (2*|γ|))| = π / 2 := by
    rw [abs_mul, abs_of_pos (show 0 < π / (2*|γ|) by positivity)]
    field_simp
  rw [← Real.cos_abs, e, Real.cos_pi_div_two, Complex.ofReal_zero, mul_zero]

end PositiveInterpolation
