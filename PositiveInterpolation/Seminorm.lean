import PositiveInterpolation.Support

noncomputable section
namespace PositiveInterpolation.Window
open Strip Real Set
open scoped ContDiff

variable {J : Type*} {f : J → ℝ → ℝ} {m : ℝ → ℕ}
  {a B C A d δ R b : ℝ} {M : ℕ} {E : Set ℝ}

/-- Insert zero so that no nonemptiness assumption on the label type is needed. -/
def samples (a : ℝ) (f : J → ℝ → ℝ) (j : ℕ) : Set ℝ :=
  insert 0 {y | ∃ (t : J) (i : ℕ) (_ : i ≤ j) (x : ℝ),
    exp (a*|x|) * ‖iteratedDeriv i (f t) x‖ = y}

def seminorm (a : ℝ) (f : J → ℝ → ℝ) (j : ℕ) := sSup (samples a f j)

/-- Definition 6.1, with the boundedness obligation kept separate from sSup. -/
structure Decays (a : ℝ) (f : J → ℝ → ℝ) : Prop where
  pos : 0 < a
  smooth : ∀ t, ContDiff ℝ ∞ (f t)
  finite : ∀ j, BddAbove (samples a f j)

theorem Decays.nonneg (h : Decays a f) (j) : 0 ≤ seminorm a f j :=
  le_csSup (h.finite j) (mem_insert _ _)

theorem Decays.mono (h : Decays a f) : Monotone (seminorm a f) := by
  intro i j hij
  apply csSup_le (show (samples a f i).Nonempty from ⟨0,mem_insert _ _⟩)
  rintro y (rfl|⟨u,l,hl,x,rfl⟩)
  · exact h.nonneg _
  exact le_csSup (h.finite j) (Or.inr ⟨u,l,hl.trans hij,x,rfl⟩)

theorem Decays.within (h : Decays a f) (t : J) (j : ℕ) :
    Within (f t) a j (seminorm a f j) :=
  fun i hi x => le_csSup (h.finite j) (Or.inr ⟨t,i,hi,x,rfl⟩)

theorem Decays.input (h : Decays a f) (t : J) : Input (f t) a (seminorm a f) := by
  refine ⟨h.pos,h.smooth t,h.mono,fun i x => ?_⟩
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
  exact h.within t i i le_rfl x

theorem Decays.fast (h : Decays a f) (t : J) : Fast (asC (f t)) a (seminorm a f 0) := by
  simpa using (h.input t).fast 0

theorem decays_of_bounds {K : ℕ → ℝ} (ha : 0 < a) (hf : ∀ t, ContDiff ℝ ∞ (f t))
    (hk : ∀ j, 0 ≤ K j) (h : ∀ t j, Within (f t) a j (K j)) :
    Decays a f ∧ ∀ j, seminorm a f j ≤ K j := by
  have hu (j) : K j ∈ upperBounds (samples a f j) := by
    rintro y (rfl|⟨t,i,hi,x,rfl⟩)
    · exact hk j
    exact h t j i hi x
  exact ⟨⟨ha,hf,fun j => ⟨_,hu j⟩⟩,fun j => csSup_le ⟨0,mem_insert _ _⟩ (hu j)⟩

/-- Lemma 6.10 in derivative form. The cluster of γ has index levels.owner γ. -/
theorem lemma610 (s : StripData m a b R M) (hf : Decays a f) (n : ℤ) (u : ℝ) :
    let Mn := sSup (values f (s.levels.box s.pos n).rim)
    ∃ v : J → ℝ → ℂ, ∀ t, ContDiff ℝ ∞ (v t) ∧
      (∀ γ j, j < m γ → iteratedDeriv j (transform (v t)) (node γ) =
        if n = s.levels.owner γ then iteratedDeriv j (transform (asC (f t))) (node γ) else 0) ∧
      (∀ j x, ‖iteratedDeriv j (v t) x‖ ≤ multiplier b (Box.cost (a/2)) 2 R j *
        exp (a*|u|) * r n ^ (M+j) * Mn * exp (-(b*|x-u|))) :=
  s.interpolate hf.nonneg hf.input n u

/-- Lemma 6.11 with both uniform seminorm bounds and the same offset for all labels. -/
theorem lemma611 (s : StripData m a (rate a B C) R M)
    (hδ : Nodes m d δ) (hb : a < B) (hc : 1 ≤ C) (hA : 1 ≤ A)
    (he : IsClosed E) (hr : room E C) (hf : Decays a f) :
    let H := low (rate a B C) d
    let K := stepConstant a B C d R M
    ∃ (p g : J → ℝ → ℝ) (c : ℕ → ℝ),
      Decays B p ∧ Decays a g ∧
      (∀ t x, 0 ≤ p t x) ∧ (∀ t x, 0 ≤ g t x) ∧ (∀ t, tsupport (p t) ⊆ E) ∧
      (∀ t γ j, j < m γ →
        iteratedDeriv j (transform (asC (p t + g t))) (node γ) =
        iteratedDeriv j (transform (asC (f t))) (node γ) + if γ = 0 then (c j : ℂ) else 0) ∧
      (∀ j, seminorm B p j ≤ K j * exp (H/δ+(a+B)*C*A) * seminorm a f (j+loss M a B C)) ∧
      (∀ j, seminorm a g j ≤ K j * exp (H/δ-A) * seminorm a f (j-1)) := by
  intro H K
  have hk (j) : 0 ≤ K j := add_nonneg (env_pos _ _) (env_pos _ _)
  obtain ⟨p,g,c,h⟩ := s.support hδ hb hc hA he hr hf.nonneg hf.input
  have hp := decays_of_bounds (hf.pos.trans hb) (fun t => (h t).1)
    (fun j => mul_nonneg (mul_nonneg (hk j) (exp_pos _).le) (hf.nonneg _))
    (fun t => (h t).2.2.2.2.2.2.1)
  have hg := decays_of_bounds hf.pos (fun t => (h t).2.1)
    (fun j => mul_nonneg (mul_nonneg (hk j) (exp_pos _).le) (hf.nonneg _))
    (fun t => (h t).2.2.2.2.2.2.2)
  exact ⟨p,g,c,hp.1,hg.1,fun t => (h t).2.2.1,fun t => (h t).2.2.2.1,
    fun t => (h t).2.2.2.2.1,fun t => (h t).2.2.2.2.2.1,hp.2,hg.2⟩

end PositiveInterpolation.Window
