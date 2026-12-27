import PositiveInterpolation.Assemble

noncomputable section
namespace PositiveInterpolation.Window
open Real Strip Filter Topology
open scoped ContDiff ComplexConjugate

def node (γ : ℝ) := (γ:ℂ) * Complex.I
@[simp] theorem node_re (γ : ℝ) : (node γ).re = 0 := by simp [node]
theorem node_conj (γ : ℝ) : conj (node γ) = node (-γ) := by simp [node]

/-- The unique cluster containing the node supplies its data. -/
def Interpolates (v : ℤ → ℝ → ℂ) (m : ℝ → ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ γ, 0 < m γ → ∃ i : ℤ,
    (m γ : ℕ∞) ≤ analyticOrderAt (transform (v i) - transform (asC f)) (node γ) ∧
    ∀ n, n ≠ i → (m γ : ℕ∞) ≤ analyticOrderAt (transform (v n)) (node γ)

variable {a B C A d δ : ℝ} {M : ℕ} {v : ℤ → ℝ → ℂ} {u mass : ℤ → ℝ}
  {N D T : ℕ → ℝ} {m : ℝ → ℕ} {E : Set ℝ}

theorem Batches.matches {f : ℝ → ℝ} (h : Batches v u mass a B C A M N D)
    (hf : Fast (asC f) a (N 0)) (hv : Interpolates v m f)
    (γ : ℝ) (j : ℕ) (hj : j < m γ) :
    jet j (node γ) (combination v) = jet j (node γ) (asC f) := by
  obtain ⟨i,hi,ho⟩ := hv γ (by omega)
  have hj' := ENat.coe_le_coe.mpr (show j+1 ≤ m γ from hj)
  exact cluster_sum (h.ha.trans h.hB) h.fast (charge_sum _ _ _ _ _ _) (node_re γ)
    hf i (hj'.trans hi) (fun n hn => hj'.trans (ho n hn))

def offset (u mass : ℤ → ℝ) (Q : ℝ → ℝ) (j : ℕ) := (jet j 0 (correction u mass Q)).re

theorem real_zero {g : ℝ → ℂ} {b L : ℝ} (hg : Fast g b L)
    (hr : Strip.realPart g = g) (j : ℕ) : jet j 0 g = ((jet j 0 g).re : ℂ) := by
  have he := jet_real hg (z := 0) rfl j
  rw [hr, map_zero] at he
  calc
    _ = _ := he
    _ = _ := by apply Complex.ext <;> simp

/-- One application of the support construction, given the packets of
Lemma 6.10 and their common bounds (6.6)–(6.7). All labels use the same
mass, centers and cutoff. N l is the input seminorm times the constant in
(6.6), with the zero-order packet constant absorbed. -/
theorem support_step {J : Type*} (f : J → ℝ → ℝ)
    (hδ : Nodes m d δ) (ha : 0 < a) (hb : a < B) (hc : 1 ≤ C) (hA : 1 ≤ A)
    (he : IsClosed E) (hr : room E C) (ht : good T)
    (hf : ∀ t, Fast (asC (f t)) a (N 0))
    (packets : ∀ u, centers E C A M u → ∃ mass, ∀ t,
      ∃ v, Batches v u mass a B C A M N D ∧ Interpolates v m (f t)) :
    let b := rate a B C
    let H := low b d / δ
    let Z := fun j => D j + prefactor b d j
    ∃ (P g : J → ℝ → ℝ) (c : ℕ → ℝ), ∀ t,
      ContDiff ℝ ∞ (P t) ∧ ContDiff ℝ ∞ (g t) ∧
      (∀ x, 0 ≤ P t x) ∧ (∀ x, 0 ≤ g t x) ∧ tsupport (P t) ⊆ E ∧
      (∀ γ j, j < m γ →
        jet j (node γ) (asC (P t + g t)) =
        jet j (node γ) (asC (f t)) + if γ = 0 then (c j : ℂ) else 0) ∧
      (∀ j x, exp (B*|x|) * ‖iteratedDeriv j (P t) x‖ ≤
        leib T Z j * exp (H+(a+B)*C*A) * N (j+loss M a B C) * ∑' n, decay n) ∧
      (∀ j x, exp (a*|x|) * ‖iteratedDeriv j (g t) x‖ ≤
        (Z j + leib T Z j) * exp (H-A) * N (j-1) * ∑' n, decay n) := by
  obtain ⟨u,hu⟩ := choose_centers hr hA M
  obtain ⟨mass,hm⟩ := packets u hu
  choose v hv hi using hm
  have hrate : 0 < rate a B C := by unfold rate; nlinarith
  obtain ⟨Q,hQ,hz⟩ := from_majorant hrate hδ
  let p := fun t => positive (v t) u mass Q
  refine ⟨fun t => retained (p t) u A M, fun t => remainder (p t) u A M,
    offset u mass Q, fun t => ?_⟩
  have h := hv t
  obtain ⟨s1,s2,p1,p2,supp,eq,r1,r2⟩ := one_step (h.prepare hQ) ht he hu
  refine ⟨s1,s2,p1,p2,supp,?_,r1,r2⟩
  intro γ j hj
  have neg := h.matches (hf t) (hi t) (-γ) j (by rw [hδ.symm]; exact hj)
  rw [← node_conj] at neg
  unfold p
  rw [eq, h.jet_match hQ (hf t) (node_re γ) (h.matches (hf t) (hi t) γ j hj) neg]
  congr 1
  by_cases e : γ = 0
  · subst γ
    rw [if_pos rfl, show node 0 = 0 by simp [node]]
    have hs := (charge_sum a B C A M N).mul_left
      (prefactor (rate a B C) d 0 * exp (low (rate a B C) d / δ))
    have hs' := sum_fast (ha.trans hb) (h.extra_fast hQ) hs
    apply real_zero hs'
    funext x
    change ((∑' n, (extra u mass Q n x : ℂ)).re : ℂ) = _
    rw [← Complex.ofReal_tsum]
    unfold combination asC
    rw [← Complex.ofReal_tsum]
    simp
  · rw [if_neg e]
    exact h.correction_zero hQ (node_re γ)
      ((ENat.coe_le_coe.mpr (show j+1 ≤ m γ from hj)).trans (hz γ e))

end PositiveInterpolation.Window
