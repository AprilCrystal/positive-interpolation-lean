import PositiveInterpolation.JetSum

noncomputable section
namespace PositiveInterpolation.Strip
open MeasureTheory Real Window
open scoped ContDiff

def ibpConst (a : ℝ) (l : ℕ) :=
  5 ^ l * ∫ x : ℝ, exp (-(a/2*|x|))

structure Input (f : ℝ → ℝ) (a : ℝ) (N : ℕ → ℝ) : Prop where
  pos : 0 < a
  smooth : ContDiff ℝ ∞ f
  mono : Monotone N
  bound : ∀ j x, ‖iteratedDeriv j f x‖ ≤ N j * exp (-(a*|x|))

variable {f : ℝ → ℝ} {a : ℝ} {N : ℕ → ℝ} {z : ℂ}

theorem Input.fast (h : Input f a N) (j : ℕ) : Fast (asC (iteratedDeriv j f)) a (N j) := by
  have hd := h.smooth.differentiable_iteratedDeriv j (by exact_mod_cast
    (WithTop.coe_lt_top j : (j:ℕ∞) < ⊤))
  refine ⟨h.pos, ?_, Complex.continuous_ofReal.comp hd.continuous, ?_⟩
  · simpa using (norm_nonneg _).trans (h.bound j 0)
  · intro x; simpa [asC] using h.bound j x

theorem Input.parts (h : Input f a N) (hz : |z.re| < a) (j : ℕ) :
    transform (asC (iteratedDeriv j f)) z = (-z)^j * transform (asC f) z := by
  induction j with
  | zero => simp
  | succ j ih =>
    let u := fun x : ℝ => Complex.exp (z*x)
    let v := fun i => asC (iteratedDeriv i f)
    have hu (x : ℝ) : HasDerivAt u (z * u x) x := by
      simpa [u,mul_comm] using (((hasDerivAt_id' x).ofReal_comp).const_mul z).cexp
    have hv (x : ℝ) : HasDerivAt (v j) (v (j+1) x) x := by
      have hd := h.smooth.differentiable_iteratedDeriv j (by exact_mod_cast
        (WithTop.coe_lt_top j : (j:ℕ∞) < ⊤)) x
      unfold v; rw [iteratedDeriv_succ]; exact hd.hasDerivAt.ofReal_comp
    have hi : Integrable ((fun x => z * u x) * v j) := by
      change Integrable (fun x => z * u x * v j x)
      simp_rw [mul_assoc]
      exact ((h.fast j).int hz).const_mul z
    have e := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv
      ((h.fast (j+1)).int hz) hi ((h.fast j).int hz)
    simp_rw [mul_assoc, integral_const_mul] at e
    change transform (asC (iteratedDeriv (j+1) f)) z =
      -(z * transform (asC (iteratedDeriv j f)) z) at e
    rw [e, ih, pow_succ]; ring

theorem Input.estimate (h : Input f a N) (hz : |z.re| ≤ a/2) (n : ℤ)
    (hn : |z.im - n| ≤ 2) (l : ℕ) :
    ‖transform (asC f) z‖ ≤ ibpConst a l * N l / r n ^ l := by
  have ha := h.pos
  let I := ∫ x : ℝ, exp (-(a/2*|x|))
  have hI : 0 ≤ I := integral_nonneg (fun _ => (exp_pos _).le)
  have hbd (j : ℕ) : ‖z‖ ^ j * ‖transform (asC f) z‖ ≤ N j * I := by
    have hf := h.fast j
    have hi := hf.int (by linarith : |z.re| < a)
    rw [← norm_neg z, ← norm_pow, ← norm_mul, ← h.parts (by linarith : |z.re| < a)]
    apply (norm_integral_le_integral_norm (coeff (asC (iteratedDeriv j f)) z)).trans
    unfold I; rw [← integral_const_mul]
    apply integral_mono hi.norm ((decay_int (by positivity : 0 < a/2)).const_mul _)
    intro x
    apply (hf.est z x).trans
    apply mul_le_mul_of_nonneg_left _ hf.pos
    rw [exp_le_exp, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hm : max 1 ‖z‖ ^ l * ‖transform (asC f) z‖ ≤ N l * I := by
    rcases le_total 1 ‖z‖ with h1|h1
    · rw [max_eq_right h1]; exact hbd l
    · rw [max_eq_left h1, one_pow, one_mul]
      simpa using (hbd 0).trans (mul_le_mul_of_nonneg_right (h.mono (Nat.zero_le l)) hI)
  have hr : r n ≤ 5 * max 1 ‖z‖ := by
    unfold r
    rw [abs_sub_comm] at hn
    linarith [abs_sub_abs_le_abs_sub (n:ℝ) z.im, Complex.abs_im_le_norm z,
      le_max_left (1:ℝ) ‖z‖, le_max_right (1:ℝ) ‖z‖]
  rw [le_div_iff₀ (pow_pos (rp n) l), mul_comm]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (rp n).le hr l) (norm_nonneg _)).trans
  rw [mul_pow, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ) ≤ 5^l)).trans_eq
    (by unfold ibpConst I; ring)

end PositiveInterpolation.Strip
