import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace PositiveInterpolation
open Real

def seed (b x : ℝ) := 1 / cosh (b*x)

def step (b h : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  cosh (b*h) * (f (x+h) + f (x-h)) / 2

theorem step_mono (b h : ℝ) {f g : ℝ → ℝ} (hf : f ≤ g) : step b h f ≤ step b h g :=
  fun x => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (hf _) (hf _)) (cosh_pos _).le) (by norm_num)

/-- The product of the shifted denominators lies between cosh² u and cosh² u cosh² v. -/
theorem sandwich (u v : ℝ) :
    1 / cosh u ≤ cosh v * (1 / cosh (u+v) + 1 / cosh (u-v)) / 2 ∧
    cosh v * (1 / cosh (u+v) + 1 / cosh (u-v)) / 2 ≤ cosh v ^ 2 / cosh u := by
  have prod : cosh (u+v) * cosh (u-v) = cosh u ^ 2 + sinh v ^ 2 := by
    rw [cosh_add, cosh_sub]
    calc
      _ = cosh u ^ 2 * cosh v ^ 2 - sinh u ^ 2 * sinh v ^ 2 := by ring
      _ = _ := by rw [cosh_sq u, cosh_sq v]; ring
  have s : cosh (u+v) + cosh (u-v) = 2 * cosh u * cosh v := by
    rw [cosh_add, cosh_sub]; ring
  have p := cosh_pos u
  have r := cosh_pos (u+v)
  have t := cosh_pos (u-v)
  have eq : cosh v * (1 / cosh (u+v) + 1 / cosh (u-v)) / 2 =
      cosh v ^ 2 * cosh u / (cosh u ^ 2 + sinh v ^ 2) := by
    rw [← prod]
    field_simp
    linear_combination s
  rw [eq]
  constructor
  · field_simp
    rw [cosh_sq v, cosh_sq u]
    nlinarith [sq_nonneg (sinh u * sinh v)]
  · field_simp
    nlinarith [sq_nonneg (cosh v * sinh v)]

theorem seed_bounds (b h x : ℝ) :
    seed b x ≤ step b h (seed b) x ∧
    step b h (seed b) x ≤ cosh (b*h) ^ 2 * seed b x := by
  unfold step seed
  rw [mul_add b x h, mul_sub b x h, ← mul_div_assoc (cosh (b*h) ^ 2), mul_one]
  exact sandwich _ _

theorem cosh_exp (v : ℝ) : cosh v ≤ exp |v| := by
  rw [cosh_eq]
  linarith [exp_le_exp.mpr (le_abs_self v), exp_le_exp.mpr (neg_le_abs v)]

theorem seed_decay {b : ℝ} (hb : 0 ≤ b) (x : ℝ) :
    exp (-(b*|x|)) ≤ seed b x ∧ seed b x ≤ 2 * exp (-(b*|x|)) := by
  rw [show b*|x| = |b*x| by rw [abs_mul, abs_of_nonneg hb], exp_neg]
  unfold seed
  constructor
  · rw [← one_div]
    exact one_div_le_one_div_of_le (cosh_pos _) (cosh_exp _)
  · rw [← div_eq_mul_inv, div_le_div_iff₀ (cosh_pos _) (exp_pos _)]
    rw [← cosh_abs (b*x), cosh_eq]
    linarith [exp_pos (-|b*x|)]

def cost (v : ℝ) := min (2 * |v|) (v^2)

theorem step_cost (v : ℝ) : cosh v ^ 2 ≤ exp (cost v) := by
  unfold cost
  rw [Monotone.map_min (show Monotone exp from fun _ _ h => exp_le_exp.mpr h)]
  apply le_min
  · rw [two_mul, exp_add, ← sq]
    exact pow_le_pow_left₀ (cosh_pos _).le (cosh_exp _) _
  · calc
      _ ≤ exp (v^2 / 2) ^ 2 := pow_le_pow_left₀ (cosh_pos _).le (cosh_le_exp_half_sq _) _
      _ = _ := by rw [sq (exp _), ← exp_add]; ring_nf

end PositiveInterpolation
