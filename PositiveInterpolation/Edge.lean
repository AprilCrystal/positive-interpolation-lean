import PositiveInterpolation.Cuts
import PositiveInterpolation.Divisor

/-! A pointwise lower bound on both kinds of edges. Far away the cost
is quadratic in inverse distance. A near factor pays one distance at the cut. -/
noncomputable section
namespace PositiveInterpolation.Window.Paired
open Real Grid Strip

def margin (a : ℝ) := min (a/2) (1/4)
def fee (a b : ℝ) := 25*shift b + 2*shift b^2*(1+4/margin a)^2

variable {a b : ℝ} {z : ℂ} {n : ℤ}

theorem margin_pos (ha : 0 < a) : 0 < margin a := by unfold margin; positivity

theorem fee_pos (hb : 0 < b) (a : ℝ) : 0 < fee a b := by
  have := shift_pos hb; unfold fee; positivity

theorem denom_upper (hb : 0 < b) (hz : z ∈ wide b) (x : ℝ) :
    ‖denom b x z‖^2 ≤ ‖z-node x‖^2 + 2*shift b^2 := by
  rw [denom_sq]
  change |z.re| < _ at hz
  have hl : 2*z.re ≤ shift b := by unfold shift; linarith [le_abs_self z.re]
  nlinarith [mul_le_mul_of_nonneg_left hl (shift_pos hb).le]

theorem distance (hy : |z.im-n| ≤ 2) (x : ℝ) :
    2+|x-n| ≤ 4+‖z-node x‖ := by
  have h := Complex.abs_im_le_norm (z-node x)
  rw [Complex.sub_im,node_im,abs_sub_comm] at h
  linarith [abs_sub_le x z.im (n:ℝ)]

private theorem exp_compare {u v t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t)
    (h : v^2 ≤ u^2 + t*u^2) : v ≤ exp t * u := by
  have hsq : v^2 ≤ ((1+t)*u)^2 := by
    rw [mul_pow]
    nlinarith [mul_nonneg (show 0 ≤ t+t^2 by positivity) (sq_nonneg u)]
  have hl : v ≤ (1+t)*u := by nlinarith [show 0 ≤ (1+t)*u by positivity]
  exact hl.trans (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp t]) hu)

theorem far (ha : 0 < a) (hb : 0 < b) (hz : z ∈ wide b) (hy : |z.im-n| ≤ 2)
    (x : ℝ) (hx : margin a ≤ ‖z-node x‖) :
    1 ≤ exp (fee a b*qWeight n x) * ‖atom b x z‖ := by
  have hd := margin_pos ha
  have hr := shift_pos hb
  have h₁ : 2+|x-n| ≤ (1+4/margin a)*‖z-node x‖ := by
    apply (distance hy x).trans
    have hh := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 4/margin a)
    rw [div_mul_cancel₀ _ hd.ne'] at hh
    linarith
  have h₂ : 2*shift b^2 ≤ fee a b*qWeight n x * ‖z-node x‖^2 := by
    rw [qWeight,← div_eq_mul_one_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 2)
      (by positivity : 0 ≤ 2*shift b^2)).trans
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sq_nonneg _)
  rw [atom,norm_div,← mul_div_assoc,le_div_iff₀ (norm_pos_iff.mpr (denom_ne hb hz x)),one_mul]
  exact exp_compare (norm_nonneg _)
    (mul_nonneg (fee_pos hb a).le (weight_pos _ _).le)
    ((denom_upper hb hz x).trans (add_le_add le_rfl h₂))

theorem near (hb : 0 < b) (hz : z ∈ wide b) (hy : |z.im-n| ≤ 2) (x : ℝ)
    (hx : ‖z-node x‖ < margin a) :
    |z.im-x| ≤ exp (fee a b*qWeight n x) * ‖atom b x z‖ := by
  have hr := shift_pos hb
  have hm : ‖z-node x‖ < 1/4 := hx.trans_le (min_le_right _ _)
  have hx' : 2+|x-n| ≤ 5 := by linarith [distance hy x]
  have hR : shift b ≤ fee a b * qWeight n x := by
    rw [qWeight,← div_eq_mul_one_div,le_div_iff₀ (by positivity)]
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx' 2) hr.le).trans
    unfold fee
    linarith [show 0 ≤ 2*shift b^2*(1+4/margin a)^2 by positivity]
  have he : ‖denom b x z‖ ≤ exp (fee a b * qWeight n x) := by
    apply (norm_add_le (z-node x) (shift b : ℂ)).trans
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    linarith [add_one_le_exp (fee a b * qWeight n x)]
  have hi := Complex.abs_im_le_norm (z-node x)
  rw [Complex.sub_im,node_im] at hi
  rw [atom,norm_div,← mul_div_assoc,le_div_iff₀ (norm_pos_iff.mpr (denom_ne hb hz x)),mul_comm]
  exact mul_le_mul he hi (abs_nonneg _) (exp_pos _).le

/-- Handle a vertical edge or a horizontal cut at y, using the same
local product on both. The top edge is the next rectangle's bottom. -/
theorem edge_factor (ha : 0 < a) (hb : 0 < b) (hz : z ∈ wide b) (hy : |z.im-n| ≤ 2)
    {y : ℝ} (hl : (n:ℝ)+1/4 ≤ y) (hu : y ≤ n+1/2)
    (hedge : a/2 ≤ |z.re| ∨ z.im = y) (x : ℝ) :
    toll n y x ≤ exp (fee a b * qWeight n x) * ‖atom b x z‖ := by
  rcases le_or_gt (margin a) ‖z-node x‖ with h|h
  · exact (toll_le (by linarith) (by linarith) x).trans (far ha hb hz hy x h)
  have he : z.im = y := by
    rcases hedge with ht|ht
    · have hr := Complex.abs_re_le_norm (z-node x)
      rw [Complex.sub_re,node_re,sub_zero] at hr
      exact False.elim (h.not_ge (((min_le_left _ _).trans ht).trans hr))
    · exact ht
  have hi := Complex.abs_im_le_norm (z-node x)
  rw [Complex.sub_im,node_im,he] at hi
  have hi' := abs_lt.mp (hi.trans_lt (h.trans_le (min_le_right _ _)))
  rw [toll,if_pos (show (n:ℝ) ≤ x ∧ x ≤ n+1 by constructor <;> linarith [hi'.1,hi'.2]),← he]
  exact near hb hz hy x h

end PositiveInterpolation.Window.Paired
