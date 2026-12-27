import PositiveInterpolation

open PositiveInterpolation

#print axioms PositiveInterpolation.Nodes.of_unit_intervals
#print axioms PositiveInterpolation.positive_majorant
#print axioms PositiveInterpolation.Strip.Control.jets
#print axioms PositiveInterpolation.Strip.Control.estimate
#print axioms PositiveInterpolation.Window.tail_scale
#print axioms PositiveInterpolation.Window.keep_scale
#print axioms PositiveInterpolation.Window.support_step
#print axioms PositiveInterpolation.Window.Family.packets
#print axioms PositiveInterpolation.Window.cut_bounds
#print axioms PositiveInterpolation.Strip.Fast.jet_eq
#print axioms PositiveInterpolation.Strip.Input.estimate
#print axioms PositiveInterpolation.Window.Contours.support
#print axioms PositiveInterpolation.Strip.Box.inside_near
#print axioms PositiveInterpolation.Strip.Box.outside_near
#print axioms PositiveInterpolation.Window.StripData.interpolate
#print axioms PositiveInterpolation.Window.StripData.support
#print axioms PositiveInterpolation.Window.lemma610
#print axioms PositiveInterpolation.Window.lemma611
#print axioms PositiveInterpolation.Window.Example.model

#print axioms PositiveInterpolation.Window.Example.triple_interpolation
#print axioms PositiveInterpolation.Window.Example.triple_half_line

-- Regression checks for both signs, repeated nodes, and finite-list padding.
example {r : ℝ} (hr : 0 < r) :
    copies (fun i => if i < 2 then r else 0) (-r) 3 = 2 := by
  simp [copies, abs_of_pos hr, hr.ne]
  decide

example (b : ℝ) (f : ℝ → ℝ) : step b 0 f = f := by
  funext x
  simp [step]
