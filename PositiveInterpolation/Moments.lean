import PositiveInterpolation.Cluster

noncomputable section
namespace PositiveInterpolation.Strip
open MeasureTheory Real Topology Filter

/-- Pointwise exponential decay, with no assumptions on derivatives. -/
structure Fast (f : ℝ → ℂ) (a C : ℝ) : Prop where
  rate : 0 < a
  pos : 0 ≤ C
  cont : Continuous f
  bound : ∀ x : ℝ, ‖f x‖ ≤ C * exp (-(a*|x|))

def mulX (f : ℝ → ℂ) (x : ℝ) := f x * x
def coeff (f : ℝ → ℂ) (z : ℂ) (x : ℝ) := Complex.exp (z*x) * f x
def jet (j : ℕ) (z : ℂ) (f : ℝ → ℂ) := transform (mulX^[j] f) z

variable {f : ℝ → ℂ} {a C : ℝ} {z : ℂ}

theorem Fast.x (h : Fast f a C) : Fast (mulX f) (a/2) (C/(a/2)) := by
  have ha := h.rate
  have hc := h.pos
  have hf := h.cont
  refine ⟨by positivity, by positivity, by unfold mulX; fun_prop, ?_⟩
  intro x
  rw [mulX, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hx : |x| ≤ exp (a/2*|x|) / (a/2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [add_one_le_exp (a/2*|x|)]
  apply (mul_le_mul (h.bound x) hx (abs_nonneg _) (by positivity)).trans_eq
  rw [show -(a/2*|x|) = -(a*|x|) + a/2*|x| by ring, exp_add]
  ring

theorem factors (ha : 0 < a) (j : ℕ) :
    ∃ d c : ℝ, 0 < d ∧ 0 ≤ c ∧ ∀ f C, Fast f a C → Fast (mulX^[j] f) d (C*c) := by
  induction j with
  | zero => exact ⟨a,1,ha,by norm_num,fun f C h => by simpa using h⟩
  | succ j ih =>
    obtain ⟨d,c,hd,hc,h⟩ := ih
    refine ⟨d/2,c/(d/2),by positivity,by positivity,fun f C hf => ?_⟩
    rw [Function.iterate_succ_apply', ← mul_div_assoc]
    exact (h f C hf).x

theorem Fast.est (h : Fast f a C) (z : ℂ) (x : ℝ) :
    ‖coeff f z x‖ ≤ C * exp (-((a-|z.re|)*|x|)) := by
  rw [coeff, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  apply (mul_le_mul (exp_le_exp.mpr (show z.re*x ≤ |z.re| * |x| by
    rw [← abs_mul]; exact le_abs_self _)) (h.bound x) (norm_nonneg _) (exp_pos _).le).trans_eq
  rw [mul_left_comm, ← exp_add]; ring_nf

theorem Fast.int (h : Fast f a C) (hz : |z.re| < a) : Integrable (coeff f z) := by
  have hf := h.cont
  apply ((decay_int (sub_pos.mpr hz)).const_mul C).mono'
  exact (show Continuous (coeff f z) by unfold coeff; fun_prop).aestronglyMeasurable
  exact Eventually.of_forall (h.est z)

theorem Fast.derivative (h : Fast f a C) (hz : |z.re| < a/4) :
    HasDerivAt (transform f) (transform (mulX f) z) z := by
  have ha := h.rate
  have hf := h.cont
  let r := (a/4-|z.re|)/2
  have hr : 0 < r := by unfold r; linarith
  have bd : ∀ᵐ x : ℝ, ∀ w ∈ Metric.ball z r, ‖coeff (mulX f) w x‖ ≤
      C/(a/2) * exp (-(a/4*|x|)) := by
    filter_upwards with x
    intro w hw
    have hwr : |w.re| ≤ a/4 := by
      have ht := Complex.abs_re_le_norm (w-z)
      rw [Complex.sub_re] at ht
      rw [Metric.mem_ball, dist_eq_norm] at hw
      unfold r at hw
      linarith [abs_sub_abs_le_abs_sub w.re z.re]
    apply (h.x.est w x).trans
    apply mul_le_mul_of_nonneg_left _ h.x.pos
    rw [exp_le_exp, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hd : ∀ᵐ x : ℝ, ∀ w ∈ Metric.ball z r,
      HasDerivAt (fun y => coeff f y x) (coeff (mulX f) w x) w := by
    filter_upwards with x
    intro w _
    unfold coeff mulX
    convert (((hasDerivAt_id' w).mul_const (x : ℂ)).cexp).mul_const (f x) using 1
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := coeff f) (F' := coeff (mulX f)) hr
    (Eventually.of_forall fun w => (show Continuous (coeff f w) by unfold coeff; fun_prop).aestronglyMeasurable)
    (h.int (by linarith : |z.re| < a)) (h.x.int (by linarith : |z.re| < a/2)).aestronglyMeasurable
    bd ((decay_int (by positivity : 0 < a/4)).const_mul _) hd).2

theorem Fast.jet_eq (h : Fast f a C) (hz : z.re = 0) (j : ℕ) :
    jet j z f = iteratedDeriv j (transform f) z := by
  induction j generalizing f a C with
  | zero => simp [jet]
  | succ j ih =>
    have he : deriv (transform f) =ᶠ[𝓝 z] transform (mulX f) := by
      filter_upwards [(band_open (a/4)).mem_nhds (show z ∈ band (a/4) by
        change |z.re| < _; rw [hz, abs_zero]; exact div_pos h.rate (by norm_num))] with w hw
      exact (h.derivative hw).deriv
    rw [iteratedDeriv_succ', he.iteratedDeriv_eq j, ← ih h.x]
    unfold jet
    rw [Function.iterate_succ_apply]

end PositiveInterpolation.Strip
