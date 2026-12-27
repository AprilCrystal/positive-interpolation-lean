import PositiveInterpolation.Moments

noncomputable section
namespace PositiveInterpolation.Strip
open MeasureTheory Real Topology Filter
open scoped ComplexConjugate

variable {f g : ℝ → ℂ} {a C b D : ℝ} {z : ℂ} {j : ℕ}

theorem Fast.analytic (h : Fast f a C) (hz : z.re = 0) : AnalyticAt ℂ (transform f) z := by
  have hd : DifferentiableOn ℂ (transform f) (band (a/4)) :=
    fun _ hw => (h.derivative hw).differentiableAt.differentiableWithinAt
  apply hd.analyticAt ((band_open _).mem_nhds _)
  change |z.re| < _
  rw [hz,abs_zero]
  exact div_pos h.rate (by norm_num)

/-- Differentiate the local factorization, losing one order at each step. -/
theorem vanishes {F : ℂ → ℂ} (hf : AnalyticAt ℂ F z)
    (ho : (↑(j+1 : ℕ) : ℕ∞) ≤ analyticOrderAt F z) : iteratedDeriv j F z = 0 := by
  induction j generalizing F with
  | zero =>
    rw [iteratedDeriv_zero]
    exact apply_eq_zero_of_analyticOrderAt_ne_zero (ne_of_gt (lt_of_lt_of_le (by simp) ho))
  | succ j ih =>
    obtain ⟨g,hg,he⟩ := (natCast_le_analyticOrderAt hf).mp ho
    rw [iteratedDeriv_succ']
    apply ih hf.deriv
    apply (natCast_le_analyticOrderAt hf.deriv).mpr
    refine ⟨fun w => (↑(j+1+1 : ℕ) : ℂ) * g w + (w-z)*deriv g w, ?_, ?_⟩
    · have := hg.deriv
      fun_prop
    · change F =ᶠ[𝓝 z] (fun w => (w-z)^(j+1+1) * g w) at he
      filter_upwards [he.deriv, hg.eventually_analyticAt] with w hw ha
      have h := (((hasDerivAt_id' w).sub_const z).pow (j+1+1)).mul ha.differentiableAt.hasDerivAt
      rw [hw, smul_eq_mul]
      apply h.deriv.trans
      simp only [Nat.add_sub_cancel, Pi.pow_apply]
      ring

theorem jet_of_order (hf : Fast f a C) (hz : z.re = 0)
    (ho : (↑(j+1 : ℕ) : ℕ∞) ≤ analyticOrderAt (transform f) z) : jet j z f = 0 := by
  rw [hf.jet_eq hz]
  exact vanishes (hf.analytic hz) ho

theorem jet_eq_of_order (hf : Fast f a C) (hg : Fast g b D) (hz : z.re = 0)
    (ho : (↑(j+1 : ℕ) : ℕ∞) ≤ analyticOrderAt (transform f - transform g) z) :
    jet j z f = jet j z g := by
  rw [hf.jet_eq hz, hg.jet_eq hz]
  have ha := hf.analytic hz
  have hb := hg.analytic hz
  have ht := vanishes (ha.sub hb) ho
  rw [iteratedDeriv_sub (ha.contDiffAt) (hb.contDiffAt)] at ht
  exact sub_eq_zero.mp ht

theorem Fast.translate (hf : Fast f a C) (u : ℝ) :
    Fast (fun x => f (x-u)) a (C * exp (a*|u|)) := by
  have ha := hf.rate
  have hc := hf.pos
  refine ⟨ha, by positivity, hf.cont.comp (continuous_id.sub continuous_const), fun x => ?_⟩
  apply (hf.bound _).trans
  rw [mul_assoc, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ hc
  rw [exp_le_exp]
  have ht : |x| ≤ |x-u|+|u| := by simpa using abs_add_le (x-u) u
  nlinarith

theorem shift_transform (f : ℝ → ℂ) (u : ℝ) :
    transform (fun x => f (x-u)) = (fun w : ℂ => Complex.exp (w*u)) * transform f := by
  funext w
  unfold transform
  rw [Pi.mul_apply, ← integral_add_right_eq_self _ u, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [add_sub_cancel_right, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

theorem jet_shift_zero (hf : Fast f a C) (hz : z.re = 0)
    (ho : (↑(j+1 : ℕ) : ℕ∞) ≤ analyticOrderAt (transform f) z) (u : ℝ) :
    jet j z (fun x => f (x-u)) = 0 := by
  apply jet_of_order (hf.translate u) hz
  rw [shift_transform, analyticOrderAt_mul (by fun_prop) (hf.analytic hz)]
  exact ho.trans le_add_self

end PositiveInterpolation.Strip
