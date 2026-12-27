import PositiveInterpolation.Density

/-! Logarithmic windows in Lemma 6.11. Both estimates use the same summable sequence. -/
noncomputable section
namespace PositiveInterpolation.Window
open Real

def r (n : ℤ) : ℝ := 2 + |(n : ℝ)|
def decay (n : ℤ) := 1 / r n ^ 2
def width (M : ℕ) (A : ℝ) (n : ℤ) := A + (M + 3 : ℝ) * log (r n)
def loss (M : ℕ) (a B C : ℝ) : ℕ := ⌈(M : ℝ) + 2 + (a+B)*C*(M+3)⌉₊
def rate (a B C : ℝ) := B + 4 + 8*a*C

theorem r_one (n : ℤ) : 1 ≤ r n := by unfold r; linarith [abs_nonneg (n : ℝ)]
theorem rp (n : ℤ) : 0 < r n := zero_lt_one.trans_le (r_one n)
theorem dp (n : ℤ) : 0 < decay n := by have := rp n; unfold decay; positivity

theorem decay_sum : Summable decay := by
  rw [summable_int_iff_summable_nat_and_neg]
  have p : Summable (fun n : ℕ => decay n) := by
    rw [← summable_nat_add_iff 2]
    have hs : Summable (fun n : ℕ => 1 / ((n:ℝ)+2)^2) := by
      simpa using (summable_nat_add_iff 2).mpr
        (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    apply hs.of_nonneg_of_le (fun i => (dp _).le)
    intro i
    unfold decay r
    push_cast
    rw [abs_of_nonneg (by positivity : 0 ≤ (i:ℝ)+2)]
    apply one_div_le_one_div_of_le (by positivity)
    apply pow_le_pow_left₀ (by positivity) _; linarith
  exact ⟨p, by simpa [decay, r] using p⟩

variable {a B C A L u x : ℝ} {M : ℕ}
theorem width_one (hA : 1 ≤ A) (M : ℕ) (n : ℤ) : 1 ≤ width M A n :=
  hA.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (log_nonneg (r_one n))))

theorem keep_geom (ha : 0 < a) (hB : a < B) (hC : 1 ≤ C) (hu : |u| ≤ C*L) (x : ℝ) :
    B*|x| + a*|u| - rate a B C * |x-u| ≤ (a+B)*C*L := by
  have hx : |x| ≤ |x-u| + |u| := by simpa using abs_add_le (x-u) u
  have hb : B ≤ rate a B C := by unfold rate; nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hb (abs_nonneg (x-u)),
    mul_le_mul_of_nonneg_left hx (ha.trans hB).le,
    mul_le_mul_of_nonneg_left hu (show 0 ≤ a+B by linarith)]

theorem tail_geom (ha : 0 < a) (hB : a < B) (hC : 1 ≤ C)
    (hu : |u| ≤ C*L) (hx : L/4 ≤ |x-u|) :
    a*|x| + a*|u| - rate a B C * |x-u| ≤ -L := by
  have ht : |x| ≤ |x-u| + |u| := by simpa using abs_add_le (x-u) u
  unfold rate
  nlinarith [mul_le_mul_of_nonneg_left ht ha.le, mul_le_mul_of_nonneg_left hu ha.le,
    mul_le_mul_of_nonneg_left hx (show 0 ≤ 8*a*C by nlinarith),
    mul_le_mul_of_nonneg_right hB.le (abs_nonneg (x-u))]

theorem keep_scale (a B C A : ℝ) (M j : ℕ) (n : ℤ) :
    exp ((a+B)*C*width M A n) * r n^(M+j) / r n^(j+loss M a B C) ≤
      exp ((a+B)*C*A) * decay n := by
  have hr := rp n
  have h := mul_le_mul_of_nonneg_right (Nat.le_ceil ((M : ℝ)+2+(a+B)*C*(M+3)))
    (log_nonneg (r_one n))
  unfold decay width
  rw [← exp_log hr] -- eliminate powers below with exp_nat_mul
  simp only [log_exp, ← exp_nat_mul, one_div, ← exp_neg, ← exp_add, ← exp_sub, exp_le_exp]
  push_cast
  unfold loss
  linarith

theorem tail_scale (A : ℝ) (M j : ℕ) (n : ℤ) :
    exp (-width M A n) * r n^(M+j) / r n^(j-1) ≤ exp (-A) * decay n := by
  have hr := rp n
  have hj : (j : ℝ) ≤ ((j-1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : j ≤ j-1+1)
  have h := mul_le_mul_of_nonneg_right hj (log_nonneg (r_one n))
  unfold decay width
  rw [← exp_log hr]
  simp only [log_exp, ← exp_nat_mul, one_div, ← exp_neg, ← exp_add, ← exp_sub, exp_le_exp]
  push_cast
  linarith
end PositiveInterpolation.Window
