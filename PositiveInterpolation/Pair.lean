import PositiveInterpolation.Mass
import PositiveInterpolation.OneStep

/-! The paired factors of (6.5). Bounds hold in a larger open strip,
so they apply on compact subsets up to the two original boundary lines. -/
noncomputable section
namespace PositiveInterpolation.Window.Paired
open Strip

def shift (b : ℝ) := 4*(b+1)
def wide (b : ℝ) := band (3*(b+1)/2)
def denom (b x : ℝ) (z : ℂ) := z - node x + (shift b : ℂ)
def atom (b x : ℝ) (z : ℂ) := (z - node x) / denom b x z
def pair (b x : ℝ) : ℂ → ℂ :=
  if x < 0 then 1 else if x = 0 then atom b 0 else atom b x * atom b (-x)
def piece (m : ℝ → ℕ) (b x : ℝ) : ℂ → ℂ := pair b x ^ m x
def product (m : ℝ → ℕ) (b : ℝ) (z : ℂ) := ∏' x : ℝ, piece m b x z

variable {b : ℝ} {z : ℂ} {m : ℝ → ℕ}
theorem shift_pos (hb : 0 < b) : 0 < shift b := by unfold shift; positivity
theorem wide_open (b : ℝ) : IsOpen (wide b) := band_open _
theorem widen (hb : 0 < b) (hz : |z.re| ≤ b+1) : z ∈ wide b := by
  change |z.re| < _; linarith

@[simp] theorem node_im (x : ℝ) : (node x).im = x := by simp [node]

theorem denom_sq (x : ℝ) (z : ℂ) :
    ‖denom b x z‖ ^ 2 = ‖z - node x‖ ^ 2 + (shift b ^ 2 + 2*shift b*z.re) := by
  simp only [denom,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.sub_re,
    Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,node_re]; ring

variable (hb : 0 < b)
include hb

theorem denom_one (hz : z ∈ wide b) (x : ℝ) : 1 ≤ ‖denom b x z‖ := by
  apply le_trans _ (Complex.abs_re_le_norm _)
  apply le_trans _ (le_abs_self _)
  simp only [denom,Complex.add_re,Complex.sub_re,Complex.ofReal_re,node_re,shift]
  change |z.re| < _ at hz
  linarith [(abs_lt.mp hz).1]

theorem denom_ne (hz : z ∈ wide b) (x : ℝ) : denom b x z ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (denom_one hb hz x))

theorem atom_le (hz : z ∈ wide b) (x : ℝ) : ‖atom b x z‖ ≤ 1 := by
  rw [atom,norm_div,div_le_iff₀ (norm_pos_iff.mpr (denom_ne hb hz x)),one_mul]
  change |z.re| < _ at hz
  have hs : 0 ≤ shift b + 2*z.re := by unfold shift; linarith [(abs_lt.mp hz).1]
  nlinarith [denom_sq (b := b) x z,mul_nonneg (shift_pos hb).le hs,norm_nonneg (denom b x z)]

theorem pair_le (hz : z ∈ wide b) (x : ℝ) : ‖pair b x z‖ ≤ 1 := by
  unfold pair; split
  · simp
  split
  · exact atom_le hb hz _
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_one₀ (atom_le hb hz _) (norm_nonneg _) (atom_le hb hz _)

theorem piece_le (hz : z ∈ wide b) (x : ℝ) : ‖piece m b x z‖ ≤ 1 := by
  rw [piece,Pi.pow_apply,norm_pow]; exact pow_le_one₀ (norm_nonneg _) (pair_le hb hz _)

theorem atom_diff (x : ℝ) : DifferentiableOn ℂ (atom b x) (wide b) :=
  (differentiableOn_id.sub (differentiableOn_const _)).div
    (by unfold denom node; fun_prop) (fun _ h => denom_ne hb h x)

theorem pair_diff (x : ℝ) : DifferentiableOn ℂ (pair b x) (wide b) := by
  unfold pair; split
  · exact differentiableOn_const _
  split
  · exact atom_diff hb _
  · exact (atom_diff hb _).mul (atom_diff hb _)

theorem piece_diff (x : ℝ) : DifferentiableOn ℂ (piece m b x) (wide b) :=
  (pair_diff hb x).pow _

/-- Opposite signs cancel the term of order 1/x. -/
theorem paired_identity (hz : z ∈ wide b) (x : ℝ) :
    atom b x z * atom b (-x) z - 1 =
      -((shift b : ℂ) * (2*z + (shift b : ℂ))) / (denom b x z * denom b (-x) z) := by
  unfold atom
  have h := denom_ne hb hz x
  have h' := denom_ne hb hz (-x)
  field_simp
  simp only [denom,node,Complex.ofReal_neg]; ring

theorem compare (hz : z ∈ wide b) {C : ℝ} (hC : ‖z‖ ≤ C) (x : ℝ) :
    2+|x| ≤ (3+C)*‖denom b x z‖ := by
  have hi := Complex.abs_im_le_norm (denom b x z)
  rw [show (denom b x z).im = z.im - x by simp [denom],abs_sub_comm] at hi
  have h1 := denom_one hb hz x
  have h2 := (Complex.abs_im_le_norm z).trans hC
  nlinarith [abs_sub_abs_le_abs_sub x z.im,abs_nonneg z.im]

omit hb in
theorem power_bound {w : ℂ} (hw : ‖w‖ ≤ 1) (l : ℕ) :
    ‖w^l - 1‖ ≤ l * ‖w-1‖ := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ,show w^l*w-1 = (w^l-1)*w+(w-1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Nat.cast_succ]
    linarith [mul_le_of_le_one_right (norm_nonneg (w^l-1)) hw]

def major (b C : ℝ) := 8 + shift b * (2*C+shift b) * (3+C)^2

theorem pair_bound (hz : z ∈ wide b) {C : ℝ} (hC : ‖z‖ ≤ C) (x : ℝ) :
    ‖pair b x z - 1‖ ≤ major b C * qWeight 0 x := by
  have hs := shift_pos hb
  have hc := (norm_nonneg _).trans hC
  rw [qWeight,Int.cast_zero,sub_zero,← div_eq_mul_one_div,le_div_iff₀ (by positivity)]
  unfold pair
  split
  · simp only [Pi.one_apply,sub_self,norm_zero,zero_mul]; unfold major; positivity
  split
  · next hx =>
      subst x
      have h := (norm_sub_le (atom b 0 z) 1).trans
        (add_le_add (atom_le hb hz 0) (norm_one (α := ℂ)).le)
      rw [abs_zero]
      unfold major
      linarith [show 0 ≤ shift b * (2*C+shift b) * (3+C)^2 by positivity]
  rw [Pi.mul_apply,paired_identity hb hz,norm_div,norm_neg,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  have hp := norm_pos_iff.mpr (denom_ne hb hz x)
  have hm := norm_pos_iff.mpr (denom_ne hb hz (-x))
  have ht : ‖2*z + (shift b:ℂ)‖ ≤ 2*C+shift b := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
    norm_num; linarith
  have hc₁ := compare hb hz hC x
  have hc₂ := compare hb hz hC (-x)
  rw [abs_neg] at hc₂
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have h0 : 0 ≤ 2+|x| := by positivity
  apply (mul_le_mul (mul_le_mul_of_nonneg_left ht hs.le)
    (show (2+|x|)^2 ≤ (3+C)*‖denom b x z‖*((3+C)*‖denom b (-x) z‖) by
      rw [sq]; exact mul_le_mul hc₁ hc₂ h0 (by positivity)) (sq_nonneg _) (by positivity)).trans
  unfold major
  nlinarith [mul_pos hp hm]

theorem piece_bound (hz : z ∈ wide b) {C : ℝ} (hC : ‖z‖ ≤ C) (x : ℝ) :
    ‖piece m b x z - 1‖ ≤ major b C * ((m x:ℝ) * qWeight 0 x) := by
  rw [piece,Pi.pow_apply]
  apply (power_bound (pair_le hb hz x) _).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (pair_bound hb hz hC x) (by positivity)

end PositiveInterpolation.Window.Paired
