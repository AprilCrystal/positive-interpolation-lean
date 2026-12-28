import PositiveInterpolation

open PositiveInterpolation

#print axioms PositiveInterpolation.Nodes.of_unit_intervals
#print axioms PositiveInterpolation.Census.exists_gap
#print axioms PositiveInterpolation.positive_majorant
#print axioms PositiveInterpolation.Window.mass_bound
#print axioms PositiveInterpolation.Window.Paired.formula65
#print axioms PositiveInterpolation.Window.Grid.distances
#print axioms PositiveInterpolation.Window.lemma68
#print axioms PositiveInterpolation.Window.standardStrip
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
#print axioms PositiveInterpolation.Window.triangular
#print axioms PositiveInterpolation.Window.iterate
#print axioms PositiveInterpolation.Window.centered
#print axioms PositiveInterpolation.Window.translate_data
#print axioms PositiveInterpolation.theorem64
#print axioms PositiveInterpolation.theorem64_of_intervals

#print axioms PositiveInterpolation.Window.Example.model
#print axioms PositiveInterpolation.Window.Example.triple_interpolation
#print axioms PositiveInterpolation.Window.Example.triple_half_line
#print axioms PositiveInterpolation.Window.Example.lattice_nodes
#print axioms PositiveInterpolation.Window.Example.lattice_half_line
#print axioms PositiveInterpolation.Window.Example.no_separation
#print axioms PositiveInterpolation.Window.Example.blocks_gap
#print axioms PositiveInterpolation.Window.Example.sparse_interpolation
#print axioms PositiveInterpolation.Window.Example.lower64
#print axioms PositiveInterpolation.Window.Example.two_sided64

-- Regression checks for both signs, repeated nodes, and finite-list padding.
example {r : ℝ} (hr : 0 < r) :
    copies (fun i => if i < 2 then r else 0) (-r) 3 = 2 := by
  simp [copies, abs_of_pos hr, hr.ne]
  decide

example (b : ℝ) (f : ℝ → ℝ) : step b 0 f = f := by
  funext x
  simp [step]

-- Both signs of a nonzero node share one factor. At zero there is
-- a single atom, even when every nonzero frequency is absent.
open PositiveInterpolation.Window PositiveInterpolation.Window.Paired

example (b : ℝ) : pair b 0 = atom b 0 := by simp [pair]

example {b y : ℝ} (hy : 0 < y) :
    pair b y = atom b y * atom b (-y) ∧ pair b (-y) = 1 := by
  simp [pair,hy.not_gt,hy.ne',hy]

-- Endpoints are included in (6.2). This also tests negative centers.
example (T : ℝ) : roomAt (Set.Iic (-T)) 1 (-T) := roomAt_Iic _
