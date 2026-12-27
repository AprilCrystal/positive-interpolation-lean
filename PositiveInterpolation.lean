import PositiveInterpolation.Contours
import PositiveInterpolation.Link
import PositiveInterpolation.Cluster
import PositiveInterpolation.Majorant
import Mathlib.Topology.Compactness.Lindelof

namespace PositiveInterpolation
open Real

/-- Translate Definition 6.2 and the gap in Theorem 6.4 into the weaker
assumptions used by the construction. The sum bound is stated for every
finite subset of the unit interval, with multiplicity zero outside Γ. -/
theorem Nodes.of_unit_intervals {m : ℝ → ℕ} {D δ : ℝ}
    [DiscreteTopology (Function.support m)]
    (hδ : 0 < δ) (hD : 0 < D) (heven : ∀ x, m (-x) = m x)
    (hg : ∀ x, x ≠ 0 → m x ≠ 0 → δ ≤ |x|)
    (hc : ∀ (u : ℝ) (s : Finset ℝ), (∀ x ∈ s, u ≤ x ∧ x ≤ u+1) →
      (∑ x ∈ s, (m x : ℝ)) ≤ D * log (2+|u|)) : Nodes m D δ where
  gap := hδ
  density := hD
  countable := by
    haveI : Countable (Function.support m) := countable_of_Lindelof_of_discrete
    exact Set.to_countable _
  symm := heven
  separated x hx hm := by simpa [abs_of_pos hx] using hg x hx.ne' hm
  count k s hs := by simpa using hc k s hs

end PositiveInterpolation
