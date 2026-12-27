import PositiveInterpolation.Density

noncomputable section
namespace PositiveInterpolation
open Real Finset

/-- A multiplicity function is extended by zero off the nodes. Only the
positive half of the density assumption is used. -/
structure Nodes (m : ℝ → ℕ) (D δ : ℝ) : Prop where
  gap : 0 < δ
  density : 0 < D
  countable : (Function.support m).Countable
  symm : ∀ γ, m (-γ) = m γ
  separated : ∀ x, 0 < x → m x ≠ 0 → δ ≤ x
  count : ∀ (k : ℕ) (s : Finset ℝ),
    (∀ x ∈ s, (k : ℝ) ≤ x ∧ x ≤ k+1) →
    ((∑ x ∈ s, m x) : ℝ) ≤ D * log (2+k)

theorem enumerate {m : ℝ → ℕ} {D δ : ℝ} (d : Nodes m D δ) :
    ∃ a, Data a D δ ∧ ∀ γ : ℝ, γ ≠ 0 → ∃ n, m γ ≤ copies a γ n := by
  classical
  let S : Set (ℝ × ℕ) := {p | 0 < p.1 ∧ p.2 < m p.1}
  have hS : S.Countable := by
    apply (d.countable.prod (Set.countable_univ (α := ℕ))).mono
    exact fun p hp => ⟨(Nat.zero_lt_of_lt hp.2).ne', Set.mem_univ _⟩
  letI := hS.to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat S
  let p := Function.extend e (fun x : S => x.val) (fun _ => ((0 : ℝ),0))
  let a := fun i => (p i).1
  have ep (x : S) : p (e x) = x.val := he.extend_apply _ _ _
  have active (i) (hi : a i ≠ 0) : ∃ x, e x = i := by
    by_contra hn
    apply hi
    unfold a p
    rw [Function.extend_apply' _ _ _ hn]
  refine ⟨a, ⟨d.gap, d.density, ?_, ?_⟩, ?_⟩
  · intro i
    by_cases hi : a i = 0
    · exact Or.inl hi
    obtain ⟨x,rfl⟩ := active i hi
    right
    unfold a
    rw [ep]
    exact d.separated _ x.property.1 (Nat.zero_lt_of_lt x.property.2).ne'
  · intro k s hs
    have fibers (x : ℝ) : (s.filter fun i => a i = x).card ≤ m x := by
      rw [← card_range (m x)]
      apply card_le_card_of_injOn (fun i => (p i).2)
      · intro i hi
        obtain ⟨his,hi'⟩ := mem_filter.mp hi
        obtain ⟨u,rfl⟩ := active i (hs i his).1
        change (p (e u)).2 ∈ range (m x)
        rw [← hi', mem_range]
        unfold a
        rw [ep]
        exact u.property.2
      · intro i hi j hj eq
        obtain ⟨uis,ui⟩ := mem_filter.mp hi
        obtain ⟨vjs,vj⟩ := mem_filter.mp hj
        obtain ⟨u,rfl⟩ := active i (hs i uis).1
        obtain ⟨v,rfl⟩ := active j (hs j vjs).1
        have huv : p (e u) = p (e v) := Prod.ext (ui.trans vj.symm) eq
        rw [ep,ep] at huv
        exact congrArg e (Subtype.ext huv)
    have bound : s.card ≤ ∑ x ∈ s.image a, m x := by
      have ss : s.filter (fun i => a i ∈ s.image a) = s :=
        filter_true_of_mem (fun i hi => mem_image_of_mem a hi)
      have z := sum_card_fiberwise_eq_card_filter s (s.image a) a
      rw [ss] at z
      exact z.symm.le.trans (sum_le_sum fun i _ => fibers i)
    apply le_trans (Nat.cast_le.mpr bound)
    rw [Nat.cast_sum]
    apply d.count k
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (hs i hi).2
  · intro γ hγ
    have hm : m |γ| = m γ := by rcases abs_choice γ with h|h <;> simp [h,d.symm]
    let u : Fin (m γ) → S := fun j => ⟨(|γ|,j.val), abs_pos.mpr hγ, hm.symm ▸ j.isLt⟩
    let t := univ.image (e ∘ u)
    obtain ⟨n,hn⟩ := exists_nat_subset_range t
    refine ⟨n, ?_⟩
    have hcard : t.card = m γ := by
      have hu : Function.Injective u := fun _ _ h =>
        Fin.ext (congrArg (fun x : S => x.val.2) h)
      unfold t
      rw [card_image_of_injective _ (he.comp hu), card_univ, Fintype.card_fin]
    unfold copies
    rw [← card_filter]
    apply hcard.ge.trans
    apply card_le_card
    intro i hi
    refine mem_filter.mpr ⟨hn hi, ?_⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    unfold a
    rw [Function.comp_apply, ep]
end PositiveInterpolation
