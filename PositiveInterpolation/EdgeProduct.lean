import PositiveInterpolation.Edge

noncomputable section
namespace PositiveInterpolation.Window.Paired
open Real Grid Strip Finset Filter Topology

/-- A finite product of pairs counts the origin once. -/
def signed (s : Finset ℝ) :=
  (s.filter fun x => 0 ≤ x) ∪ (s.filter fun x => 0 < x).image Neg.neg

variable {m : ℝ → ℕ} {D a b : ℝ} {z : ℂ} {n : ℤ}

theorem unpair (d : Census m D) (s : Finset ℝ) :
    ∏ x ∈ signed s, ‖atom b x z‖ ^ m x = ‖∏ x ∈ s, piece m b x z‖ := by
  have hd : Disjoint (s.filter fun x => 0 ≤ x) ((s.filter fun x => 0 < x).image Neg.neg) := by
    rw [disjoint_left]
    intro x hx hh
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hh
    linarith [(mem_filter.mp hx).2,(mem_filter.mp hy).2]
  rw [signed,prod_union hd,prod_image neg_injective.injOn,prod_filter,prod_filter,
    ← prod_mul_distrib,norm_prod]
  apply prod_congr rfl
  intro x _
  rcases lt_trichotomy x 0 with h|h|h
  · simp [piece,pair,h,h.not_ge,h.not_gt]
  · subst x; simp [piece,pair]
  · simp [piece,pair,h,h.le,h.not_gt,h.ne',d.symm,mul_pow]

def exponent (a b D : ℝ) := lossRate * D + fee a b * massConst D

theorem exponent_nonneg (hb : 0 < b) (hD : 0 < D) (a : ℝ) : 0 ≤ exponent a b D :=
  add_nonneg (mul_nonneg loss_pos.le hD.le) (mul_nonneg (fee_pos hb a).le (mass_nonneg hD))

theorem signed_bound (d : Census m D) (ha : 0 < a) (hb : 0 < b)
    (hz : z ∈ wide b) (hy : |z.im-n| ≤ 2) {y : ℝ} (hg : Chosen m D n y)
    (hedge : a/2 ≤ |z.re| ∨ z.im = y) (s : Finset ℝ) :
    1 ≤ exp (exponent a b D * log (r n)) * ∏ x ∈ s, ‖atom b x z‖ ^ m x := by
  have hlocal := hg.2.2 s
  have he : ∏ x ∈ s, toll n y x ^ m x ≤
      ∏ x ∈ s, (exp (fee a b * ((m x:ℝ) * qWeight n x)) * ‖atom b x z‖ ^ m x) := by
    apply prod_le_prod (fun _ _ => pow_nonneg (toll_nonneg _ _ _) _)
    intro x _
    have h := pow_le_pow_left₀ (toll_nonneg n y x)
      (edge_factor ha hb hz hy hg.1 hg.2.1 hedge x) (m x)
    rwa [mul_pow,← exp_nat_mul,mul_left_comm] at h
  rw [prod_mul_distrib,← Real.exp_sum,← mul_sum] at he
  apply hlocal.trans
  apply (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans
  rw [← mul_assoc,← exp_add,exponent,add_mul,mul_assoc (fee a b)]
  exact mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mass_bound d n s) (fee_pos hb a).le))) (prod_nonneg fun _ _ => by positivity)

theorem edge_bound (d : Census m D) (ha : 0 < a) (hb : 0 < b)
    (hz : z ∈ wide b) (hy : |z.im-n| ≤ 2) {y : ℝ} (hg : Chosen m D n y)
    (hedge : a/2 ≤ |z.re| ∨ z.im = y) :
    1 ≤ exp (exponent a b D * log (r n)) * ‖product m b z‖ := by
  have ht : Tendsto (fun s : Finset ℝ => ∏ x ∈ s, piece m b x z)
      atTop (𝓝 (product m b z)) := hasProduct hb (weight_summable d 0) hz
  apply ge_of_tendsto (ht.norm.const_mul _)
  filter_upwards with s
  rw [← unpair d]
  exact signed_bound d ha hb hz hy hg hedge _

end PositiveInterpolation.Window.Paired
