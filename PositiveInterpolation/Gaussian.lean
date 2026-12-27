import Mathlib.Analysis.Complex.RealDeriv
import PositiveInterpolation.Scales
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.CauchyIntegral

noncomputable section
namespace PositiveInterpolation.Strip
open MeasureTheory Filter Topology Window
open scoped ContDiff FourierTransform

def line (s y : ℝ) : ℂ := s + y * Complex.I
@[simp] theorem re_line (s y : ℝ) : (line s y).re = s := by simp [line]
@[simp] theorem im_line (s y : ℝ) : (line s y).im = y := by simp [line]

def G (n : ℤ) (z : ℂ) := Complex.exp ((z - (n:ℂ)*Complex.I)^2)

theorem gaussian_norm (n : ℤ) (z : ℂ) :
    ‖G n z‖ = Real.exp (z.re^2 - (z.im - n)^2) := by
  simp [G, Complex.norm_exp, pow_two]

/-- The reciprocal window stays bounded on the small rectangle. -/
theorem inverse_bound (n : ℤ) (w : ℂ) (hw : |w.im - n| ≤ 2) :
    ‖(G n w)⁻¹‖ ≤ Real.exp 4 := by
  rw [norm_inv, gaussian_norm, ← Real.exp_neg, Real.exp_le_exp]
  nlinarith [sq_nonneg w.re, sq_abs (w.im-n), abs_nonneg (w.im-n)]

structure Packet (V : ℂ → ℂ) (b K : ℝ) (n : ℤ) : Prop where
  pos : 0 < b
  nonneg : 0 ≤ K
  diff : ∀ z : ℂ, |z.re| ≤ b → DifferentiableAt ℂ V z
  bound : ∀ z : ℂ, |z.re| ≤ b → ‖V z‖ ≤ K * Real.exp (-(z.im-n)^2)

variable {V : ℂ → ℂ} {b K s : ℝ} {n : ℤ}

def moment (b : ℝ) (j : ℕ) (t : ℝ) :=
  (b+1+|t|)^j * Real.exp (-(t^2))

theorem moment_int (hb : 0 < b) (j : ℕ) : Integrable (moment b j) := by
  have h : Integrable (fun t : ℝ => |t|^j * Real.exp (-(t^2))) := by
    have h' := (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)
      (s := (j:ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) j])).norm
    simpa [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)] using h'
  have h0 : Integrable (fun t : ℝ => Real.exp (-(t^2))) := by
    simpa using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)
  apply ((h0.const_mul ((2*(b+1))^j)).add (h.const_mul (2^j))).mono'
  · exact (show Continuous (moment b j) by unfold moment; fun_prop).aestronglyMeasurable
  filter_upwards with t
  simp only [moment, Real.norm_eq_abs, abs_of_nonneg (by positivity :
    0 ≤ (b+1+|t|)^j * Real.exp (-(t^2)))]
  by_cases ht : |t| ≤ b+1
  · apply le_add_of_le_of_nonneg _ (by positivity)
    dsimp only
    gcongr; linarith
  · apply le_add_of_nonneg_of_le (by positivity)
    dsimp only
    rw [← mul_assoc, ← mul_pow]
    gcongr; linarith

def wave (V : ℂ → ℂ) (j : ℕ) (x : ℝ) (z : ℂ) :=
  (-z)^j * Complex.exp (-z*x) * V z

theorem wave_norm (p : Packet V b K n) (hs : |s| ≤ b) (x y : ℝ) (j : ℕ) :
    ‖wave V j x (line s y)‖ ≤
      K * r n ^ j * Real.exp (-s*x) * moment b j (y-n) := by
  have hb := p.pos
  have hk := p.nonneg
  have hr := rp n
  have hz : ‖line s y‖ ≤ r n * (b+1+|y-n|) := by
    have ht : |y| ≤ |y-n| + |(n:ℝ)| := by simpa using abs_add_le (y-(n:ℝ)) n
    apply (norm_add_le (s:ℂ) ((y:ℂ)*Complex.I)).trans
    simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    unfold r
    nlinarith [abs_nonneg (y-(n:ℝ)), abs_nonneg (n:ℝ),
      mul_nonneg (abs_nonneg (n:ℝ)) (abs_nonneg (y-(n:ℝ)))]
  have h := p.bound (line s y) (by simpa using hs)
  rw [im_line] at h
  simp only [wave, norm_mul, norm_pow, norm_neg, Complex.norm_exp, Complex.mul_re,
    Complex.neg_re, re_line, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz j)
    (Real.exp_pos _).le) h (norm_nonneg _) (by positivity)).trans_eq
  unfold moment
  rw [mul_pow]; ring

theorem along_cont (p : Packet V b K n) (hs : |s| ≤ b) :
    Continuous (fun y => V (line s y)) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  exact (p.diff _ (by simpa using hs : |(line s y).re| ≤ b)).continuousAt.comp
    (show Continuous (line s) by unfold line; fun_prop).continuousAt

theorem wave_int (p : Packet V b K n) (hs : |s| ≤ b) (x : ℝ) (j : ℕ) :
    Integrable (fun y => wave V j x (line s y)) := by
  have h := along_cont p hs
  have hl : Continuous (line s) := by unfold line; fun_prop
  apply (((moment_int p.pos j).comp_sub_right (n:ℝ)).const_mul
    (K * r n ^ j * Real.exp (-s*x))).mono'
  · exact (show Continuous (fun y => wave V j x (line s y)) by unfold wave; exact Continuous.mul (by fun_prop) h).aestronglyMeasurable
  exact Eventually.of_forall fun y => wave_norm p hs x y j

def amp (V : ℂ → ℂ) (s : ℝ) (j : ℕ) (x : ℝ) :=
  ((2*Real.pi)⁻¹ : ℝ) • ∫ y : ℝ, wave V j x (line s y)

theorem amp_diff (p : Packet V b K n) (hs : |s| ≤ b) (j : ℕ) (x : ℝ) :
    HasDerivAt (amp V s j) (amp V s (j+1) x) x := by
  let F := fun (k : ℕ) (u y : ℝ) => wave V k u (line s y)
  have hF (k : ℕ) (u : ℝ) : Integrable (F k u) := wave_int p hs u k
  have hk := p.nonneg
  have hr := rp n
  have hb := p.pos
  have bd : ∀ᵐ y : ℝ, ∀ u ∈ Metric.ball x 1, ‖F (j+1) u y‖ ≤
      (K * r n ^ (j+1) * Real.exp (-s*x+|s|)) * moment b (j+1) (y-n) := by
    filter_upwards with y
    intro u hu
    apply (wave_norm p hs u y (j+1)).trans
    have hm : 0 ≤ moment b (j+1) (y-n) := by unfold moment; positivity
    rw [Metric.mem_ball, Real.dist_eq] at hu
    have t := mul_le_mul_of_nonneg_left hu.le (abs_nonneg s)
    have a := neg_le_abs (s*(u-x))
    rw [abs_mul] at a
    gcongr
    linarith
  have hd : ∀ᵐ y : ℝ, ∀ u ∈ Metric.ball x 1,
      HasDerivAt (fun v => F j v y) (F (j+1) u y) u := by
    filter_upwards with y
    intro u _
    have he := (((hasDerivAt_id' u).ofReal_comp).const_mul (-line s y)).cexp
    unfold F wave
    convert ((he.const_mul ((-line s y)^j)).mul_const (V (line s y))) using 1
    simp; ring
  have he := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F j) (F' := F (j+1)) zero_lt_one
    (Eventually.of_forall fun u => (hF j u).aestronglyMeasurable)
    (hF j x) (hF (j+1) x).aestronglyMeasurable bd
    (((moment_int hb (j+1)).comp_sub_right (n:ℝ)).const_mul _) hd).2
  exact he.const_smul ((2*Real.pi)⁻¹ : ℝ)

theorem amp_iter (p : Packet V b K n) (hs : |s| ≤ b) (j : ℕ) :
    iteratedDeriv j (amp V s 0) = amp V s j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun x => (amp_diff p hs j x).deriv

theorem amp_smooth (p : Packet V b K n) (hs : |s| ≤ b) : ContDiff ℝ ∞ (amp V s 0) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro j _
  rw [amp_iter p hs]
  exact fun x => (amp_diff p hs j x).differentiableAt

def momentConst (b : ℝ) (j : ℕ) := (2 * Real.pi)⁻¹ * ∫ t, moment b j t

theorem amp_bound (p : Packet V b K n) (hs : |s| ≤ b) (j : ℕ) (x : ℝ) :
    ‖amp V s j x‖ ≤ momentConst b j * K * r n ^ j * Real.exp (-s*x) := by
  have h := (moment_int p.pos j).comp_sub_right (n:ℝ)
  unfold amp momentConst
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (2*Real.pi)⁻¹)]
  have hi := (norm_integral_le_integral_norm (fun y => wave V j x (line s y))).trans
    (integral_mono (wave_int p hs x j).norm
      (h.const_mul (K * r n ^ j * Real.exp (-s*x))) (fun y => wave_norm p hs x y j))
  rw [integral_const_mul, integral_sub_right_eq_self] at hi
  exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (2*Real.pi)⁻¹)).trans_eq (by ring)

end PositiveInterpolation.Strip
