import PositiveInterpolation

open PositiveInterpolation

#print axioms PositiveInterpolation.Nodes.of_unit_intervals
#print axioms PositiveInterpolation.positive_majorant

-- Regression checks for both signs, repeated nodes, and finite-list padding.
example {r : ℝ} (hr : 0 < r) :
    copies (fun i => if i < 2 then r else 0) (-r) 3 = 2 := by
  simp [copies, abs_of_pos hr, hr.ne]
  decide

example (b : ℝ) (f : ℝ → ℝ) : step b 0 f = f := by
  funext x
  simp [step]
