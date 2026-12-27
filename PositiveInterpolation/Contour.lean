import PositiveInterpolation.Boundary
import PositiveInterpolation.Invert

noncomputable section
namespace PositiveInterpolation.Strip
open Set Filter Topology Metric Window
open scoped ContDiff

def band (b : ℝ) := {z : ℂ | |z.re| < b}
theorem band_open (b : ℝ) : IsOpen (band b) :=
  isOpen_lt Complex.continuous_re.abs continuous_const

theorem band_convex (b : ℝ) : Convex ℝ (band b) := by
  intro x hx y hy a c ha hc hac
  change |x.re| < b at hx
  change |y.re| < b at hy
  change |(a • x + c • y).re| < b
  rw [abs_lt] at *
  simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
  rcases lt_or_eq_of_le ha with h|h
  · constructor <;> nlinarith [mul_lt_mul_of_pos_left hx.1 h, mul_lt_mul_of_pos_left hx.2 h,
      mul_le_mul_of_nonneg_left hy.1.le hc, mul_le_mul_of_nonneg_left hy.2.le hc]
  · subst a; simp at hac; simpa [hac] using hy

variable {S : Set ℂ} {P b a D R N : ℝ} {U F : ℂ → ℂ} {n : ℤ} {M : ℕ}

/-- Geometric and analytic bounds supplied by a contour from Lemma 6.8.
Use a half-unit of the spare strip to leave room for differentiation. -/
structure Control (S : Set ℂ) (U F : ℂ → ℂ) (n : ℤ) (M : ℕ) (a b D R N : ℝ) : Prop where
  pos : 0 < a
  wide : a < b
  closed : IsClosed S
  loc : ∀ w ∈ S, |w.re| ≤ a ∧ |w.im - n| ≤ 2
  reg : DifferentiableOn ℂ U (band (b+1/2))
  derivative : ∀ z ∈ band (b+1/2), ‖deriv U z‖ ≤ D
  avoids : ∀ w ∈ S, U w ≠ 0
  inverse : ∀ w ∈ S, ‖(U w)⁻¹‖ ≤ R * r n ^ M
  data : ∀ w ∈ S, ‖F w‖ ≤ N
  constants : 0 ≤ D ∧ 0 ≤ R ∧ 0 ≤ N

def datum (n : ℤ) (u : ℝ) (F : ℂ → ℂ) (w : ℂ) :=
  Complex.exp (-(w*u)) * F w * (G n w)⁻¹

def coef (n : ℤ) (u : ℝ) (U F : ℂ → ℂ) (w : ℂ) :=
  datum n u F w * (U w)⁻¹

def level (a R N : ℝ) (n : ℤ) (M : ℕ) (u : ℝ) :=
  Real.exp (a*|u|) * N * Real.exp 4 * (R * r n ^ M)

variable (c : Control S U F n M a b D R N)
include c

theorem Control.coeff (u : ℝ) (w : ℂ) (hw : w ∈ S) :
    ‖coef n u U F w‖ ≤ level a R N n M u := by
  have h : -(w.re*u) ≤ a*|u| := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (c.loc w hw).1 (abs_nonneg _)
  simp only [coef, datum, norm_mul, Complex.norm_exp, Complex.neg_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, level]
  exact mul_le_mul (mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr h) (c.data w hw)
    (norm_nonneg _) (Real.exp_pos _).le) (inverse_bound n w (c.loc w hw).2)
      (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le c.constants.2.2))
    (c.inverse w hw) (norm_nonneg _) (by have := c.constants.2.2; positivity)

theorem Control.inside (w : ℂ) (hw : w ∈ S) : w ∈ band (b+1/2) :=
  (c.loc w hw).1.trans_lt (by linarith [c.wide])

theorem Control.slope (w z : ℂ) (hw : w ∈ S) (hz : z ∈ band (b+1/2)) :
    ‖dslope U w z‖ ≤ D := by
  by_cases e : z = w
  · rw [e, dslope_same]; exact c.derivative _ (c.inside w hw)
  rw [dslope_of_ne _ e, slope_def_field, norm_div, div_le_iff₀ (norm_sub_pos_iff.mpr e)]
  exact (band_convex _).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => c.reg.differentiableAt ((band_open _).mem_nhds hx))
    c.derivative (c.inside w hw) hz

omit c in
def spectral (L : Boundary S P) (U F : ℂ → ℂ) (n : ℤ) (u : ℝ) (z : ℂ) :=
  G n z * L.op (fun w => coef n u U F w * dslope U w z)

theorem Control.packet (L : Boundary S P) (u : ℝ) :
    Packet (spectral L U F n u) b
      (Real.exp (b^2) * (P * (level a R N n M u * D))) n := by
  have hd := c.constants.1
  have hP := L.pos
  have hb := c.pos.trans c.wide
  have hn := c.constants.2.2
  have hr := c.constants.2.1
  have hr' := rp n
  have hk : 0 ≤ level a R N n M u := by unfold level; positivity
  have bound (w : ℂ) (hw : w ∈ S) (z : ℂ) (hz : z ∈ band (b+1/2)) :
      ‖coef n u U F w * dslope U w z‖ ≤ level a R N n M u * D := by
    rw [norm_mul]
    exact mul_le_mul (c.coeff u w hw) (c.slope w z hw hz) (norm_nonneg _) hk
  refine ⟨hb, by positivity, ?_, ?_⟩
  · intro z hz
    have hz' : z ∈ band (b+1/2) := by change |z.re| < _; linarith
    obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp ((band_open _).mem_nhds hz')
    have hs := (closedBall_subset_ball (half_lt_self hε)).trans he
    unfold spectral
    refine DifferentiableAt.mul (by unfold G; fun_prop)
      (L.diff (half_pos hε) (mul_nonneg hk hd)
        (fun t w => coef n u U F w * dslope U w t) ?_ ?_)
    · intro w hw
      exact (((Complex.differentiableOn_dslope
        ((band_open _).mem_nhds (c.inside w hw))).mpr c.reg).mono hs).const_mul _
    · exact fun w hw t ht => bound w hw t (hs ht)
  · intro z hz
    have hz' : z ∈ band (b+1/2) := by change |z.re| < _; linarith
    unfold spectral
    rw [norm_mul, gaussian_norm, sub_eq_add_neg (z.re^2), Real.exp_add]
    have hsq : z.re^2 ≤ b^2 := by nlinarith [sq_abs z.re, abs_nonneg z.re]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsq)
      (Real.exp_pos _).le) (L.est _ _ (mul_nonneg hk hd) (fun w hw => bound w hw z hz'))
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
end PositiveInterpolation.Strip
