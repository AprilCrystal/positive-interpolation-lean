import PositiveInterpolation.Gaussian
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section
namespace PositiveInterpolation.Strip
open MeasureTheory Filter Topology Window Set
open scoped ContDiff FourierTransform

variable {V : ℂ → ℂ} {b K s : ℝ} {n : ℤ}

private theorem between (hs : |s| ≤ b) {t : ℝ} (ht : t ∈ uIcc 0 s) : |t| ≤ b := by
  rw [abs_le] at *
  rcases mem_uIcc.mp ht with h|h <;> constructor <;> linarith

private theorem horizontal (p : Packet V b K n) (hs : |s| ≤ b) (x : ℝ)
    (y : ℝ → ℝ) (hy : ∀ t, (y t - n)^2 = t^2) :
    Tendsto (fun t => ∫ u in (0:ℝ)..s, wave V 0 x (line u (y t))) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => Real.exp (-(t^2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_pow_atTop (by decide : 2 ≠ 0)))
  have h := (ht.const_mul (K * Real.exp (b*|x|))).mul_const |s-0|
  rw [mul_zero, zero_mul] at h
  refine squeeze_zero_norm (fun t => intervalIntegral.norm_integral_le_of_norm_le_const ?_) h
  intro u hu
  have hu' := between hs (uIoc_subset_uIcc hu)
  apply (wave_norm p hu' x (y t) 0).trans
  simp only [moment, pow_zero, mul_one, one_mul, hy]
  have hk := p.nonneg
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ hk
  rw [Real.exp_le_exp]
  exact (le_abs_self _).trans (by rw [abs_mul, abs_neg]; gcongr)

theorem shift_line (p : Packet V b K n) (hs : |s| ≤ b) :
    amp V 0 0 = amp V s 0 := by
  funext x
  have h0 : |(0:ℝ)| ≤ b := by simpa using p.pos.le
  let lo := fun t : ℝ => (n:ℝ)-t
  let hi := fun t : ℝ => (n:ℝ)+t
  have hlo : Tendsto lo atTop atBot := by
    unfold lo; simp only [sub_eq_add_neg]; exact tendsto_const_nhds.add_atBot tendsto_neg_atTop_atBot
  have hhi : Tendsto hi atTop atTop := tendsto_const_nhds.add_atTop tendsto_id
  let left := fun t => ∫ y in lo t..hi t, wave V 0 x (line 0 y)
  let right := fun t => ∫ y in lo t..hi t, wave V 0 x (line s y)
  have hl := intervalIntegral_tendsto_integral (wave_int p h0 x 0) hlo hhi
  have hr := intervalIntegral_tendsto_integral (wave_int p hs x 0) hlo hhi
  have hbot := horizontal p hs x lo (by intro; unfold lo; ring)
  have htop := horizontal p hs x hi (by intro; unfold hi; ring)
  have lim := (((hbot.sub htop).add (hr.const_mul Complex.I)).sub (hl.const_mul Complex.I))
  have he : ∀ t : ℝ,
      (∫ u in (0:ℝ)..s, wave V 0 x (line u (lo t))) -
      (∫ u in (0:ℝ)..s, wave V 0 x (line u (hi t))) +
      Complex.I * right t - Complex.I * left t = 0 := by
    intro t
    have hd : DifferentiableOn ℂ (wave V 0 x)
        ((uIcc (line 0 (lo t)).re (line s (hi t)).re) ×ℂ
          (uIcc (line 0 (lo t)).im (line s (hi t)).im)) := by
      intro z hz
      have hm := (Complex.mem_reProdIm.mp hz).1
      rw [re_line, re_line] at hm
      exact (DifferentiableAt.mul (by fun_prop) (p.diff z (between hs hm))).differentiableWithinAt
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (wave V 0 x) (line 0 (lo t)) (line s (hi t)) hd
    simp only [re_line, im_line, smul_eq_mul] at h
    exact h
  have hs' := tendsto_nhds_unique lim
    ((tendsto_const_nhds (x := (0:ℂ))).congr (fun t => (he t).symm))
  rw [sub_self, zero_add, sub_eq_zero] at hs'
  unfold amp
  exact congrArg (fun z : ℂ => ((2*Real.pi)⁻¹ : ℝ) • z)
    (mul_left_cancel₀ Complex.I_ne_zero hs').symm

theorem sharp (p : Packet V b K n) (j : ℕ) (x : ℝ) :
    ‖iteratedDeriv j (amp V 0 0) x‖ ≤
      momentConst b j * K * r n ^ j * Real.exp (-(b*|x|)) := by
  rcases le_total 0 x with hx | hx
  · have h : |b| ≤ b := (abs_of_pos p.pos).le
    rw [shift_line p h, amp_iter p h, abs_of_nonneg hx, ← neg_mul]
    exact amp_bound p h j x
  · have h : |-b| ≤ b := by rw [abs_neg, abs_of_pos p.pos]
    rw [shift_line p h, amp_iter p h, abs_of_nonpos hx, mul_neg, neg_neg]
    simpa using amp_bound p h j x

end PositiveInterpolation.Strip
