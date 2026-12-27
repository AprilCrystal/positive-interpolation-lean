import PositiveInterpolation.Box

noncomputable section
namespace PositiveInterpolation.Strip.Box
open Set Filter Topology Metric MeasureTheory

variable (b : Box) {z : ℂ}

def pole (z w : ℂ) := (w-z)⁻¹
def sq (z w : ℂ) := ((w-z)^2)⁻¹
def index (z : ℂ) := b.functional.op (pole z)

theorem away (hz : z ∈ b.core) (w) (hw : w ∈ b.rim) : w-z ≠ 0 :=
  sub_ne_zero.mpr (fun e => hw.2 (e.symm ▸ hz))

theorem pole_cont (hz : z ∉ b.rim) : ContinuousOn (pole z) b.rim :=
  (continuousOn_id.sub continuousOn_const).inv₀ (fun _ hw => sub_ne_zero.mpr
    (fun e => hz (e ▸ hw)))

theorem primitive (hz : z ∈ b.core) : b.functional.op (sq z) = 0 := by
  have hs : ContinuousOn (sq z) b.rim :=
    ((continuousOn_id.sub continuousOn_const).pow 2).inv₀
      (fun w hw => pow_ne_zero _ (b.away hz w hw))
  have hd (w) (hw : w ∈ b.rim) :
      HasDerivAt (fun t => -(pole z t)) (sq z w) w := by
    simpa [pole,sq,neg_div,one_div] using (((hasDerivAt_id' w).sub_const z).inv (b.away hz w hw)).neg
  have hh (y) (hy : y = b.lo ∨ y = b.hi) :
      (∫ x in -b.d..b.d, sq z (H y x)) = -pole z (line b.d y) - -pole z (line (-b.d) y) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => -pole z (H y x)) ?_ (intH hs hy)
    intro x hx
    have h : HasDerivAt (H y) 1 x := by
      exact (hasDerivAt_id' x).ofReal_comp.add_const ((y:ℂ)*Complex.I)
    simpa only [mul_one,Function.comp_def] using (hd _ (b.hor hy hx)).comp x h
  have hv (x) (hx : x = b.d ∨ x = -b.d) :
      Complex.I * (∫ y in b.lo..b.hi, sq z (V x y)) =
        -pole z (line x b.hi) - -pole z (line x b.lo) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y => -pole z (V x y)) ?_ ((intV hs hx).const_mul _)
    intro y hy
    have h : HasDerivAt (V x) Complex.I y := by
      simpa only [Complex.ofReal_one,one_mul] using ((hasDerivAt_id' y).ofReal_comp.mul_const Complex.I).const_add (x:ℂ)
    simpa only [mul_comm,Function.comp_def] using (hd _ (b.ver hx hy)).comp y h
  rw [b.eval hs,raw,hh _ (.inl rfl),hh _ (.inr rfl),hv _ (.inl rfl),hv _ (.inr rfl)]
  ring

theorem index_deriv (hz : z ∈ b.core) : HasDerivAt b.index 0 z := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (b.opened.mem_nhds hz)
  have sep (w) (hw : w ∈ b.rim) (t) (ht : t ∈ closedBall z (r/2)) :
      r/2 ≤ ‖w-t‖ := by
    have ha : r ≤ dist w z := le_of_not_gt (fun e => hw.2 (h (mem_ball.mpr e)))
    rw [← dist_eq_norm]
    linarith [dist_triangle w t z,mem_closedBall.mp ht]
  have hd (w t : ℂ) (hn : w-t ≠ 0) : HasDerivAt (fun y => pole y w) (sq t w) t := by
    simpa [pole,sq,one_div] using ((hasDerivAt_id' t).const_sub w).inv hn
  rw [← b.primitive hz,← show b.functional.op (fun w => deriv (fun y => pole y w) z) =
    b.functional.op (sq z) from b.functional.eqOn (fun w hw => (hd w z (b.away hz w hw)).deriv)]
  apply b.functional.hasDeriv (half_pos hr) (by positivity : 0 ≤ (r/2)⁻¹) pole
  · intro w hw t ht
    exact (hd _ _ (norm_pos_iff.mp ((half_pos hr).trans_le (sep w hw t ht)))).differentiableAt.differentiableWithinAt
  · intro w hw t ht
    rw [pole,norm_inv,← one_div,← one_div]; exact one_div_le_one_div_of_le (half_pos hr) (sep w hw t ht)

theorem index_const (hz : z ∈ b.core) : b.index z = b.index b.center := by
  apply b.convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
    (fun t ht => (b.index_deriv ht).differentiableAt.differentiableWithinAt) _ hz b.mid
  intro t ht
  rw [fderivWithin_of_isOpen b.opened ht]
  rw [(b.index_deriv ht).hasFDerivAt.fderiv]; ext; simp

end PositiveInterpolation.Strip.Box
