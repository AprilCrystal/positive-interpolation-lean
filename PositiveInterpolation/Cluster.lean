import PositiveInterpolation.Contour

noncomputable section
namespace PositiveInterpolation.Strip
open Set Filter Topology Metric Window
open scoped ContDiff

variable {S : Set ℂ} {P b a D R N : ℝ} {U F : ℂ → ℂ} {n : ℤ} {M : ℕ}

def cauchy (L : Boundary S P) (f : ℂ → ℂ) (z : ℂ) :=
  L.op fun w => f w / (w-z)

theorem cauchy_regular (L : Boundary S P) (hs : IsClosed S)
    {f : ℂ → ℂ} {C : ℝ} (hc : 0 ≤ C) (hf : ∀ w ∈ S, ‖f w‖ ≤ C)
    {z : ℂ} (hz : z ∉ S) : AnalyticAt ℂ (cauchy L f) z := by
  suffices DifferentiableOn ℂ (cauchy L f) Sᶜ from
    this.analyticAt (hs.isOpen_compl.mem_nhds hz)
  intro t ht
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (hs.isOpen_compl.mem_nhds ht)
  have distBound (w) (hw : w ∈ S) (v) (hv : v ∈ closedBall t (r/2)) :
      r/2 ≤ ‖w-v‖ := by
    have ha : r ≤ dist w t := le_of_not_gt (fun e => h (mem_ball.mpr e) hw)
    rw [← dist_eq_norm]
    linarith [dist_triangle w v t, mem_closedBall.mp hv]
  apply DifferentiableAt.differentiableWithinAt
  apply L.diff (half_pos hr) (by positivity : 0 ≤ C/(r/2))
    (fun y w => f w / (w-y))
  · intro w hw v hv
    have hn : w-v ≠ 0 := norm_pos_iff.mp ((half_pos hr).trans_le (distBound w hw v hv))
    exact (differentiableAt_const _).div (differentiableAt_const _ |>.sub
      (differentiableAt_id)) hn |>.differentiableWithinAt
  · intro w hw v hv
    rw [norm_div]
    exact (div_le_div_of_nonneg_right (hf w hw) (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left hc (half_pos hr) (distBound w hw v hv))

variable (c : Control S U F n M a b D R N)
include c

theorem Control.split (L : Boundary S P) (u : ℝ) {z : ℂ} (hz : z ∉ S) :
    spectral L U F n u z = G n z * (cauchy L (datum n u F) z -
      U z * cauchy L (coef n u U F) z) := by
  unfold spectral cauchy
  rw [← smul_eq_mul (U z), ← map_smul, ← map_sub]
  apply congrArg (G n z * ·)
  apply L.eqOn
  intro w hw
  have h : z ≠ w := fun e => hz (e.symm ▸ hw)
  dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coef]
  rw [dslope_of_ne _ h, slope_comm, slope_def_field]
  have ht := c.avoids w hw
  have hd := sub_ne_zero.mpr h.symm
  field_simp

/-- Specialize T to F inside the contour, or the zero function outside.
The hypothesis is the ordinary Cauchy formula for the rescaled datum
on a neighborhood of z, with no Hermite derivatives assumed. -/
theorem Control.jets (L : Boundary S P) (u : ℝ) {z : ℂ} (hz : |z.re| < b)
    (ho : z ∉ S) (T : ℂ → ℂ)
    (hC : cauchy L (datum n u F) =ᶠ[𝓝 z] datum n u T) :
    analyticOrderAt U z ≤
      analyticOrderAt (transform (lift (spectral L U F n u) u) - T) z := by
  have hD := c.constants.2.2
  have hR := c.constants.2.1
  have hr := rp n
  let H := fun t : ℂ => -(Complex.exp (t*u) * G n t * cauchy L (coef n u U F) t)
  have ha : AnalyticAt ℂ H z := by
    have ht := cauchy_regular L c.closed (by unfold level; positivity :
      0 ≤ level a R N n M u) (c.coeff u) ho
    have hg : AnalyticAt ℂ (G n) z :=
      ((analyticAt_id.sub analyticAt_const).fun_pow 2).cexp
    exact ((((analyticAt_id.fun_mul analyticAt_const).cexp).fun_mul hg).fun_mul ht).neg
  have hu := c.reg.analyticAt ((band_open _).mem_nhds (show z ∈ band (b+1/2) by
    change |z.re| < _; linarith))
  have he : (transform (lift (spectral L U F n u) u) - T) =ᶠ[𝓝 z] U * H := by
    filter_upwards [hC, c.closed.isOpen_compl.mem_nhds ho, (band_open b).mem_nhds hz]
      with t ht hs hb
    rw [Pi.sub_apply, invert (c.packet L u) u t hb, c.split L u hs, ht, Pi.mul_apply]
    unfold H datum
    rw [Complex.exp_neg]
    have h1 := Complex.exp_ne_zero (t*u)
    have h2 : G n t ≠ 0 := Complex.exp_ne_zero _
    field_simp
    ring
  rw [analyticOrderAt_congr he, analyticOrderAt_mul hu ha]
  exact le_self_add

theorem Control.estimate (L : Boundary S P) (u x : ℝ) (j : ℕ) :
    ‖iteratedDeriv j (lift (spectral L U F n u) u) x‖ ≤
    (momentConst b j * Real.exp (b^2) * P * D * Real.exp 4 * R) *
      Real.exp (a*|u|) * r n ^ (M+j) * N * Real.exp (-(b*|x-u|)) := by
  apply (lift_bound (c.packet L u) u x j).trans_eq
  unfold level
  rw [pow_add]
  ring
end PositiveInterpolation.Strip
