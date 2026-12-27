import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

noncomputable section
namespace PositiveInterpolation.Strip
open Set Filter Topology Metric

/-- A contour integral divided by 2πi, acting on boundary values. The bound
is used only on bounded families. A bounded integral on continuous functions
can be extended to bounded functions before extending algebraically. -/
structure Boundary (S : Set ℂ) (P : ℝ) where
  op : (ℂ → ℂ) →ₗ[ℂ] ℂ
  pos : 0 ≤ P
  est : ∀ (f : ℂ → ℂ) (C : ℝ), 0 ≤ C → (∀ w ∈ S, ‖f w‖ ≤ C) → ‖op f‖ ≤ P * C

variable {S : Set ℂ} {P : ℝ}

theorem Boundary.eqOn (L : Boundary S P) {f g : ℂ → ℂ} (h : Set.EqOn f g S) :
    L.op f = L.op g := by
  have he := L.est (f-g) 0 le_rfl (by
    intro w hw
    simp [h hw])
  simpa [sub_eq_zero] using he

private theorem slope_bound {z : ℂ} {r D : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (closedBall z r))
    (hb : ∀ t ∈ closedBall z r, ‖f t‖ ≤ D) :
    DifferentiableOn ℂ (dslope f z) (closedBall z r) ∧
    ∀ t ∈ closedBall z r, ‖dslope f z t‖ ≤ (D+D)/r := by
  have hm := closedBall_mem_nhds z hr
  have h := (Complex.differentiableOn_dslope hm).mpr hd
  refine ⟨h, fun t ht => ?_⟩
  have hc : DiffContOnCl ℂ (dslope f z) (ball z r) := by
    refine ⟨h.mono ball_subset_closedBall, ?_⟩
    rw [closure_ball _ hr.ne']
    exact h.continuousOn
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hc
  · intro w hw
    rw [frontier_ball _ hr.ne', mem_sphere, dist_eq_norm] at hw
    have hn : w ≠ z := by intro e; simp [e] at hw; linarith
    rw [dslope_of_ne _ hn, slope_def_field, norm_div, hw]
    exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
      (add_le_add (hb w (by rw [mem_closedBall, dist_eq_norm, hw]))
        (hb z (mem_closedBall_self hr.le)))) hr.le
  · rwa [closure_ball _ hr.ne']

/-- Passing a complex derivative under a bounded contour functional.
Two applications of the maximum principle give a uniform Taylor remainder. -/
theorem Boundary.hasDeriv (L : Boundary S P) {z : ℂ} {r D : ℝ} (hr : 0 < r)
    (hD : 0 ≤ D) (F : ℂ → ℂ → ℂ)
    (hd : ∀ w ∈ S, DifferentiableOn ℂ (fun t => F t w) (closedBall z r))
    (hb : ∀ w ∈ S, ∀ t ∈ closedBall z r, ‖F t w‖ ≤ D) :
    HasDerivAt (fun t => L.op (F t)) (L.op fun w => deriv (fun t => F t w) z) z := by
  let d := fun w => deriv (fun t => F t w) z
  let B := ((D+D)/r+(D+D)/r)/r
  have hB : 0 ≤ B := by unfold B; positivity
  change HasDerivAt _ (L.op d) z
  rw [hasDerivAt_iff_tendsto_slope, ← tendsto_sub_nhds_zero_iff]
  have ht : Tendsto (fun t => P * (‖t-z‖ * B)) (𝓝[≠] z) (𝓝 0) := by
    have hx : Continuous (fun t => P * (‖t-z‖ * B)) := by fun_prop
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa [ContinuousAt] using (hx.continuousAt (x := z))
  apply squeeze_zero_norm' _ ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z hr)]
    with t htz htr
  change t ≠ z at htz
  rw [slope_def_field, div_eq_inv_mul, ← smul_eq_mul, ← map_sub, ← map_smul, ← map_sub]
  apply L.est _ _ (by positivity)
  intro w hw
  let f := fun u => F u w
  obtain ⟨h1,h2⟩ := slope_bound hr (hd w hw) (hb w hw)
  have he := (slope_bound hr h1 h2).2 t htr
  change ‖(t-z)⁻¹ * (f t-f z) - deriv f z‖ ≤ _
  rw [← div_eq_inv_mul, ← slope_def_field, ← dslope_of_ne _ htz, ← dslope_same,
    ← sub_smul_dslope, norm_smul]
  exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

theorem Boundary.diff (L : Boundary S P) {z : ℂ} {r D : ℝ} (hr : 0 < r)
    (hD : 0 ≤ D) (F : ℂ → ℂ → ℂ)
    (hd : ∀ w ∈ S, DifferentiableOn ℂ (fun t => F t w) (closedBall z r))
    (hb : ∀ w ∈ S, ∀ t ∈ closedBall z r, ‖F t w‖ ≤ D) :
    DifferentiableAt ℂ (fun t => L.op (F t)) z :=
  (L.hasDeriv hr hD F hd hb).differentiableAt
end PositiveInterpolation.Strip
