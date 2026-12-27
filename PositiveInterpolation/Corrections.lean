import PositiveInterpolation.Prepare

noncomputable section
namespace PositiveInterpolation.Window
open Real Strip Filter Topology
open scoped ComplexConjugate

variable {a B C A H : ℝ} {M : ℕ} {v : ℤ → ℝ → ℂ} {u mass : ℤ → ℝ}
  {N D F : ℕ → ℝ} {Q : ℝ → ℝ}

def charge (a B C A : ℝ) (M : ℕ) (N : ℕ → ℝ) (n : ℤ) :=
  exp ((a+B)*C*A) * N (loss M a B C) * decay n

theorem charge_sum (a B C A : ℝ) (M : ℕ) (N : ℕ → ℝ) :
    Summable (charge a B C A M N) := decay_sum.mul_left _

def extra (u mass : ℤ → ℝ) (Q : ℝ → ℝ) (n : ℤ) (x : ℝ) := mass n * Q (x-u n)
def combination (v : ℤ → ℝ → ℂ) (x : ℝ) := ∑' n, v n x

variable (h : Batches v u mass a B C A M N D) (q : Major Q (rate a B C) H F)
include h

theorem Batches.charge_bound (n : ℤ) :
    mass n * exp (B*|u n|) ≤ charge a B C A M N n := by
  let l := loss M a B C
  have hn := h.hN l
  have hr := rp n
  have ht := h.center n
  have hs := keep_scale a B C A M 0 n
  rw [add_zero, zero_add] at hs
  refine (mul_le_mul_of_nonneg_right (h.size l n) (exp_pos _).le).trans ?_
  calc
    _ = N l * (exp ((a+B)*|u n|) * r n^M / r n^l) := by rw [add_mul, exp_add]; ring
    _ ≤ N l * (exp ((a+B)*C*width M A n) * r n^M / r n^l) := by
      have hp : 0 ≤ a+B := by linarith [h.ha,h.hB]
      rw [mul_assoc (a+B)]
      gcongr
    _ ≤ _ := (mul_le_mul_of_nonneg_left hs hn).trans_eq (by unfold charge l; ring)

theorem Batches.b_rate : B ≤ rate a B C := by
  unfold rate
  nlinarith [h.ha,h.hC]

theorem Batches.fast (n : ℤ) : Fast (v n) B (charge a B C A M N n) := by
  have hb := h.ha.trans h.hB
  have hm := h.pos n
  refine ⟨hb, (mul_nonneg hm (exp_pos _).le).trans (h.charge_bound n),
    (h.reg n).continuous, ?_⟩
  intro x
  have hv := h.estimate 0 n x
  rw [iteratedDeriv_zero, h.norm, pow_zero, one_mul, one_mul] at hv
  apply hv.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.charge_bound n) (exp_pos _).le)
  rw [mul_assoc, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ hm
  rw [exp_le_exp]
  have ht : |x| ≤ |x-u n| + |u n| := by simpa using abs_add_le (x-u n) (u n)
  nlinarith [mul_le_mul_of_nonneg_right h.b_rate (abs_nonneg (x-u n))]

omit h in
theorem major_fast {b : ℝ} (hb : 0 < b) (hQ : Major Q b H F) :
    Fast (asC Q) b (F 0 * exp H) := by
  refine ⟨hb, mul_nonneg (hQ.constants _) (exp_pos _).le,
    Complex.continuous_ofReal.comp hQ.reg.continuous, ?_⟩
  intro x
  have he := hQ.hi 0 x
  rw [iteratedDeriv_zero, mul_comm] at he
  rw [asC, Complex.norm_real, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  exact he

include q
theorem Batches.extra_fast (n : ℤ) :
    Fast (asC (extra u mass Q n)) B (F 0 * exp H * charge a B C A M N n) := by
  have hb := h.ha.trans h.hB
  have hm := h.pos n
  have hp := h.b_rate
  have hf := q.constants 0
  have hch := (h.fast n).pos
  refine ⟨hb, by positivity, Complex.continuous_ofReal.comp
    (continuous_const.mul (q.reg.continuous.comp (continuous_id.sub continuous_const))), ?_⟩
  intro x
  have he := (major_fast (hb.trans_le hp) q).bound (x-u n)
  rw [asC, Complex.norm_real] at he
  have ht : |x| ≤ |x-u n| + |u n| := by simpa using abs_add_le (x-u n) (u n)
  rw [asC, extra, Complex.norm_real, norm_mul, Real.norm_eq_abs, abs_of_nonneg hm]
  apply (mul_le_mul_of_nonneg_left he hm).trans
  rw [mul_left_comm, mul_assoc (F 0 * exp H)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.charge_bound n) (exp_pos _).le)
  rw [mul_assoc, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ hm
  rw [exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right hp (abs_nonneg (x-u n))]

end PositiveInterpolation.Window
