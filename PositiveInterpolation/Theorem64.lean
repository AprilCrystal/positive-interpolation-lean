import PositiveInterpolation.Passage
import PositiveInterpolation.Translation

/-! Positive Hermite interpolation, Theorem 6.4 and the upper bound
in Remark 6.12. The order loss and all constants are fixed before f,
the labels, the closed set and its center are supplied. -/
noncomputable section
namespace PositiveInterpolation
open Window Strip Real

variable {J : Type*} {m : ℝ → ℕ} {a B C D δ T : ℝ}
  {E : Set ℝ} {f : J → ℝ → ℝ}

/-- Theorem 6.4 with an arbitrary valid lower bound δ. The same function
works for every derivative order. Only the exponential factor depends
on δ. The gain in (6.8) keeps the order loss independent of iteration. -/
theorem theorem64 (d : Nodes m D δ) (ha : 0 < a) (hb : a < B) (hc : 1 ≤ C)
    (he : IsClosed E) (hr : roomAt E C T) (hf : Decays a f) :
    ∃ (P : J → ℝ → ℝ) (c : ℕ → ℝ), Decays B P ∧
      (∀ t x, 0 ≤ P t x) ∧ (∀ t, tsupport (P t) ⊆ E) ∧
      (∀ t γ j, j < m γ →
        iteratedDeriv j (transform (asC (P t)) - transform (asC (f t))) (node γ) =
          if γ = 0 then (c j : ℂ) else 0) ∧
      (∀ j, seminorm B (recenter T P) j ≤
        constant64 a B C D j * exp (growth a B C D / δ) * exp (a*|T|) *
        seminorm a f (j + loss64 a B C D)) := by
  obtain ⟨hg,hs⟩ := hf.recentered T
  have he' : IsClosed ((fun x => T+x) ⁻¹' E) :=
    he.preimage (continuous_const.add continuous_id)
  obtain ⟨p,c,hp,hpos,hsupp,hjets,hest⟩ := centered d ha hb hc he' hr.center hg
  refine ⟨place T p,shiftCorrection T c,hp.placed T,fun t x => hpos t (x-T),
    place_support he hsupp,?_,?_⟩
  · intro t γ j hj
    simpa only [place_recenter] using translate_data hp hg hjets T t γ j hj
  · intro j
    rw [recenter_place,mul_assoc _ (exp (a*|T|))]
    exact (hest j).trans (mul_le_mul_of_nonneg_left (hs _)
      (mul_nonneg (constant64_nonneg _ _ _ _ _) (exp_pos _).le))

/-- Direct entry from (6.1). The gap is chosen from the frequencies
before the support set and the input. No separate discreteness proof
is needed, and zero and finite node sets are permitted. -/
theorem theorem64_of_intervals (hD : 0 < D) (hs : ∀ x, m (-x) = m x)
    (hc : ∀ (u : ℝ) (s : Finset ℝ), (∀ x ∈ s, u ≤ x ∧ x ≤ u+1) →
      (∑ x ∈ s, (m x : ℝ)) ≤ D * log (2+|u|)) :
    ∃ δ > 0, (∀ γ, γ ≠ 0 → m γ ≠ 0 → δ ≤ |γ|) ∧
      ∀ (a B C T : ℝ) (E : Set ℝ) (f : J → ℝ → ℝ),
      0 < a → a < B → 1 ≤ C → IsClosed E → roomAt E C T → Decays a f →
      ∃ (P : J → ℝ → ℝ) (c : ℕ → ℝ), Decays B P ∧
        (∀ t x, 0 ≤ P t x) ∧ (∀ t, tsupport (P t) ⊆ E) ∧
        (∀ t γ j, j < m γ →
          iteratedDeriv j (transform (asC (P t)) - transform (asC (f t))) (node γ) =
            if γ = 0 then (c j : ℂ) else 0) ∧
        (∀ j, seminorm B (recenter T P) j ≤
          constant64 a B C D j * exp (growth a B C D / δ) * exp (a*|T|) *
          seminorm a f (j + loss64 a B C D)) := by
  obtain ⟨δ,hδ,d⟩ := (Census.of_intervals hD hs hc).exists_gap
  refine ⟨δ,hδ,?_,fun _ _ _ _ _ _ => theorem64 d⟩
  intro γ hγ hm
  apply d.separated _ (abs_pos.mpr hγ)
  rcases abs_choice γ with he|he <;> simpa only [he,hs] using hm

end PositiveInterpolation
