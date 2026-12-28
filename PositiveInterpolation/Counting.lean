import PositiveInterpolation.Nodes
import PositiveInterpolation.Scales

/-! Unit-interval counting, independent of a lower bound at zero. -/
noncomputable section
namespace PositiveInterpolation
open Real Finset Window

/-- The part of (6.1) used below. No gap, discreteness or enumeration is needed. -/
structure Census (m : ℝ → ℕ) (D : ℝ) : Prop where
  density : 0 < D
  symm : ∀ x, m (-x) = m x
  count : ∀ (k : ℕ) (s : Finset ℝ),
    (∀ x ∈ s, (k : ℝ) ≤ x ∧ x ≤ k+1) →
    (↑(∑ x ∈ s, m x) : ℝ) ≤ D * log (2+k)

variable {m : ℝ → ℕ} {D δ : ℝ}

theorem Nodes.census (h : Nodes m D δ) : Census m D :=
  ⟨h.density,h.symm,fun k s hs => by simpa using h.count k s hs⟩

theorem Census.of_intervals (hD : 0 < D) (hs : ∀ x, m (-x) = m x)
    (hc : ∀ (u : ℝ) (s : Finset ℝ), (∀ x ∈ s, u ≤ x ∧ x ≤ u+1) →
      (∑ x ∈ s, (m x : ℝ)) ≤ D * log (2+|u|)) : Census m D :=
  ⟨hD,hs,fun k s h => by simpa using hc k s h⟩

namespace Census

def localSet (m : ℝ → ℕ) (n : ℤ) :=
  {γ : ℝ | (n:ℝ) ≤ γ ∧ γ ≤ n+1 ∧ 0 < m γ}

variable (h : Census m D)
include h

theorem unit (n : ℤ) (s : Finset ℝ) (hs : ∀ x ∈ s, (n : ℝ) ≤ x ∧ x ≤ n+1) :
    (↑(∑ x ∈ s, m x) : ℝ) ≤ D * log (r n) := by
  rcases le_or_gt 0 n with hn|hn
  · have he : (n.toNat : ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg hn
    have hk := h.count n.toNat s (by rw [he]; exact hs)
    rwa [r,abs_of_nonneg (by exact_mod_cast hn : (0:ℝ) ≤ n),← he]
  · let k := (-n-1).toNat
    have he : (k : ℝ) = -(n:ℝ)-1 := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -n-1)
    have hk := h.count k (s.image Neg.neg) (by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      rw [he]; constructor <;> linarith [(hs x hx).1,(hs x hx).2])
    rw [sum_image neg_injective.injOn] at hk
    simp only [h.symm] at hk
    apply hk.trans
    apply mul_le_mul_of_nonneg_left _ h.density.le
    apply Real.log_le_log (by positivity)
    unfold r; rw [he]; linarith [neg_le_abs (n:ℝ)]

theorem finite (n : ℤ) : (localSet m n).Finite := by
  by_contra hinf
  obtain ⟨N,hN⟩ := exists_nat_gt (D * log (r n))
  obtain ⟨s,hs,he⟩ := Set.Infinite.exists_subset_card_eq hinf N
  have hle : s.card ≤ ∑ x ∈ s, m x := by
    simpa using sum_le_sum (s := s) (f := fun _ => (1:ℕ)) (g := m)
      (fun x hx => (hs hx).2.2)
  apply hN.not_ge
  rw [← he]
  exact (Nat.cast_le.mpr hle).trans (h.unit n s fun x hx => ⟨(hs hx).1,(hs hx).2.1⟩)

theorem countable : (Function.support m).Countable := by
  apply (Set.countable_iUnion (fun n => (h.finite n).countable)).mono
  intro x hx
  exact Set.mem_iUnion.mpr ⟨⌊x⌋,Int.floor_le x,(Int.lt_floor_add_one x).le,
    Nat.pos_of_ne_zero hx⟩

theorem with_gap (hδ : 0 < δ) (hg : ∀ x, 0 < x → m x ≠ 0 → δ ≤ x) :
    Nodes m D δ := ⟨hδ,h.density,h.countable,h.symm,hg,fun k s hs => by simpa using h.count k s hs⟩

theorem exists_gap : ∃ δ > 0, Nodes m D δ := by
  classical
  let s := insert (1:ℝ) ((h.finite 0).toFinset.filter (fun x => 0 < x))
  have hs : s.Nonempty := ⟨1,mem_insert_self _ _⟩
  have hp : 0 < s.min' hs := by
    have hm := min'_mem s hs
    rcases mem_insert.mp hm with he|he
    · rw [he]; norm_num
    · exact (mem_filter.mp he).2
  refine ⟨_,hp,h.with_gap hp ?_⟩
  intro x hx hmx
  rcases le_total 1 x with h1|h1
  · exact (min'_le _ 1 (mem_insert_self _ _)).trans h1
  apply min'_le
  apply mem_insert_of_mem
  exact mem_filter.mpr ⟨(h.finite 0).mem_toFinset.mpr
    (by simpa [localSet] using And.intro hx.le (And.intro h1 (Nat.pos_of_ne_zero hmx))),hx⟩

end Census

/-- Translate Definition 6.2 and the gap in Theorem 6.4 into the weaker
assumptions used by the construction. The sum bound is stated for every
finite subset of the unit interval, with multiplicity zero outside Γ. -/
theorem Nodes.of_unit_intervals {m : ℝ → ℕ} {D δ : ℝ}
    (hδ : 0 < δ) (hD : 0 < D) (heven : ∀ x, m (-x) = m x)
    (hg : ∀ x, x ≠ 0 → m x ≠ 0 → δ ≤ |x|)
    (hc : ∀ (u : ℝ) (s : Finset ℝ), (∀ x ∈ s, u ≤ x ∧ x ≤ u+1) →
      (∑ x ∈ s, (m x : ℝ)) ≤ D * log (2+|u|)) : Nodes m D δ := by
  apply (Census.of_intervals hD heven hc).with_gap hδ
  intro x hx hm
  simpa [abs_of_pos hx] using hg x hx.ne' hm

end PositiveInterpolation
