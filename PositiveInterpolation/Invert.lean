import PositiveInterpolation.ShiftLine

noncomputable section
namespace PositiveInterpolation.Strip
open MeasureTheory Filter Topology Window
open scoped ContDiff FourierTransform

def slice (V : ℂ → ℂ) (s t : ℝ) := V (line s (2*Real.pi*t))
def lift (V : ℂ → ℂ) (u x : ℝ) := amp V 0 0 (x-u)
def transform (v : ℝ → ℂ) (z : ℂ) := ∫ x : ℝ, Complex.exp (z*x) * v x

variable {V : ℂ → ℂ} {b K s : ℝ} {n : ℤ}

theorem fourier_slice (V : ℂ → ℂ) (s x : ℝ) :
    𝓕 (slice V s) x = Complex.exp (s*x : ℂ) * amp V s 0 x := by
  rw [Real.fourierIntegral_real_eq_integral_exp_smul, amp,
    ← abs_of_pos (by positivity : 0 < (2*Real.pi)⁻¹),
    ← Measure.integral_comp_mul_left (fun y => wave V 0 x (line s y)),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [smul_eq_mul, slice, wave, pow_zero, one_mul]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  unfold line
  push_cast
  ring

theorem slice_int (p : Packet V b K n) (hs : |s| ≤ b) : Integrable (slice V s) := by
  apply (integrable_comp_mul_left_iff (fun y => V (line s y))
    (by positivity : 2*Real.pi ≠ 0)).mpr
  simpa [wave] using wave_int p hs 0 0

theorem fourier_int (p : Packet V b K n) (hs : |s| < b) : Integrable (𝓕 (slice V s)) := by
  have h0 : |(0:ℝ)| ≤ b := by simpa using p.pos.le
  have he : 𝓕 (slice V s) = fun x : ℝ => Complex.exp (s*x : ℂ) * amp V 0 0 x := by
    funext x
    rw [fourier_slice, shift_line p hs.le]
  rw [he]
  apply ((decay_int (sub_pos.mpr hs)).const_mul |momentConst b 0 * K|).mono'
  · exact Continuous.aestronglyMeasurable ((by fun_prop : Continuous
      (fun x : ℝ => Complex.exp (s*x : ℂ))).mul (amp_smooth p h0).continuous)
  filter_upwards with x
  have h := sharp p 0 x
  rw [iteratedDeriv_zero, pow_zero, mul_one] at h
  simp only [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  calc
    _ ≤ Real.exp (|s| * |x|) * (|momentConst b 0 * K| * Real.exp (-(b*|x|))) :=
      mul_le_mul (Real.exp_le_exp.mpr (by rw [← abs_mul]; exact le_abs_self _))
        (h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le))
        (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [mul_left_comm, ← Real.exp_add]; ring_nf

theorem invert (p : Packet V b K n) (u : ℝ) (z : ℂ) (hz : |z.re| < b) :
    transform (lift V u) z = Complex.exp (z*u) * V z := by
  let t := z.im / (2*Real.pi)
  have he : 2*Real.pi*t = z.im := mul_div_cancel₀ _ (by positivity)
  have hline : line z.re (2*Real.pi*t) = z := by rw [he]; exact Complex.re_add_im z
  have hi := (slice_int p hz.le).fourier_inversion (fourier_int p hz)
    (show ContinuousAt (slice V z.re) t from (along_cont p hz.le).continuousAt.comp
      (show Continuous (fun x : ℝ => 2*Real.pi*x) by fun_prop).continuousAt)
  rw [Real.fourierIntegralInv_eq_fourierIntegral_neg,
    Real.fourierIntegral_real_eq_integral_exp_smul] at hi
  have ht : slice V z.re t = V z := congrArg V hline
  unfold transform
  rw [← integral_add_right_eq_self _ u, ← ht, ← hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [lift, add_sub_cancel_right, smul_eq_mul, fourier_slice, ← shift_line p hz.le]
  rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  have ht2 := congrArg Complex.ofReal he
  push_cast at ht2
  linear_combination -(x : ℂ) * (Complex.re_add_im z) - (Complex.I * x) * ht2

theorem lift_smooth (p : Packet V b K n) (u : ℝ) : ContDiff ℝ ∞ (lift V u) :=
  (amp_smooth p (by simpa using p.pos.le : |(0:ℝ)| ≤ b)).comp
    (contDiff_id.sub contDiff_const)

theorem lift_bound (p : Packet V b K n) (u x : ℝ) (j : ℕ) :
    ‖iteratedDeriv j (lift V u) x‖ ≤
    momentConst b j * K * r n ^ j * Real.exp (-(b*|x-u|)) := by
  unfold lift
  simp only [sub_eq_add_neg, iteratedDeriv_comp_add_const]
  exact sharp p j (x-u)
end PositiveInterpolation.Strip
