import PositiveInterpolation.Contraction
import PositiveInterpolation.Rectangles
import PositiveInterpolation.Seminorm

/-! Iterate 6.11 with one fixed value of A. Constants referring to the gap
at zero are separated from all derivative losses. -/
noncomputable section
namespace PositiveInterpolation.Window
open Real Strip

def degree64 (a B C D : ℝ) := contourDegree a (rate a B C) D
def loss64 (a B C D : ℝ) := loss (degree64 a B C D) a B C
def oneCost (a B C D : ℝ) := stepConstant a B C D 1 (degree64 a B C D)
def growth (a B C D : ℝ) := (1+(a+B)*C) * low (rate a B C) D
def scale64 (a B C D δ : ℝ) :=
  exp ((a+B)*C*buffer (oneCost a B C D)) * exp (growth a B C D / δ)

theorem cost_nonneg (a B C D : ℝ) (j : ℕ) : 0 ≤ oneCost a B C D j :=
  add_nonneg (env_pos _ _) (env_pos _ _)

theorem scale_pos (a B C D δ : ℝ) : 0 < scale64 a B C D δ :=
  mul_pos (exp_pos _) (exp_pos _)

theorem rate_gt {a B C : ℝ} (ha : 0 < a) (hb : a < B) (hc : 1 ≤ C) :
    a < rate a B C := by unfold rate; nlinarith

variable {J : Type*} {m : ℝ → ℕ} {E : Set ℝ} {f : J → ℝ → ℝ}
  {a B C D δ : ℝ}

/-- Retained functions p n, successive remainders g n with g 0 = f,
and one sequence of common real corrections for all labels. -/
structure Chain (m : ℝ → ℕ) (E : Set ℝ) (a B W : ℝ) (K : ℕ → ℝ) (k : ℕ)
    (f : J → ℝ → ℝ) where
  g : ℕ → J → ℝ → ℝ
  p : ℕ → J → ℝ → ℝ
  c : ℕ → ℕ → ℝ
  initial : g 0 = f
  inputs : ∀ n, Decays a (g n)
  outputs : ∀ n, Decays B (p n)
  positive : ∀ n t x, 0 ≤ p n t x
  supported : ∀ n t, tsupport (p n t) ⊆ E
  jets : ∀ n t γ j, j < m γ →
    jet j (node γ) (asC (p n t)) + jet j (node γ) (asC (g (n+1) t)) =
    jet j (node γ) (asC (g n t)) + if γ = 0 then (c n j : ℂ) else 0
  keep : ∀ n j, seminorm B (p n) j ≤ K j * W * seminorm a (g n) (j+k)
  drop : ∀ n j, seminorm a (g (n+1)) j ≤
    K j * exp (-buffer K) * seminorm a (g n) (j-1)
  coeff : ∀ j, 0 ≤ K j
  scale : 0 ≤ W

theorem add_transform_deriv {p g : J → ℝ → ℝ} (hp : Decays B p) (hg : Decays a g)
    (hb : a < B) (t : J) (γ : ℝ) (j : ℕ) :
    iteratedDeriv j (transform (asC (p t + g t))) (node γ) =
    jet j (node γ) (asC (p t)) + jet j (node γ) (asC (g t)) := by
  have hs := fast_of_within_add hg.pos hb (hp.smooth t).continuous (hg.smooth t).continuous
    (hp.within t 0) (hg.within t 0)
  have he : asC (p t + g t) = asC (p t) + asC (g t) := by
    funext x; simp [asC]
  rw [← hs.jet_eq (node_re γ),he,jet_add (hp.fast t) (hg.fast t) (node_re γ)]

def iterate (d : Nodes m D δ) (ha : 0 < a) (hb : a < B) (hc : 1 ≤ C)
    (he : IsClosed E) (hr : room E C) (hf : Decays a f) :
    Chain m E a B (scale64 a B C D δ) (oneCost a B C D) (loss64 a B C D) f := by
  let K := oneCost a B C D
  let H := low (rate a B C) D
  let A := buffer K + H/δ
  have hA : 1 ≤ A := by
    have hrate := ha.trans (rate_gt ha hb hc)
    have hD := d.density
    have hδ := d.gap
    have hh : 0 ≤ H := by
      unfold H low
      exact mul_nonneg (by positivity) (log_nonneg (by norm_num))
    have hk : 0 ≤ K 0 := cost_nonneg _ _ _ _ _
    unfold A buffer; linarith [div_nonneg hh hδ.le]
  have hscale : exp (H/δ+(a+B)*C*A) = scale64 a B C D δ := by
    unfold scale64 growth A H K
    rw [← exp_add]; congr 1; ring
  have hdrop : H/δ-A = -buffer K := by unfold A; ring
  let s := standardStrip d.census ha (rate_gt ha hb hc)
  let Y := {u : J → ℝ → ℝ // Decays a u}
  choose p g c h using (fun u : Y => lemma611 s d hb hc hA he hr u.prop)
  let nextStep : Y → Y := fun u => ⟨g u,(h u).2.1⟩
  let state := fun n : ℕ => nextStep^[n] (⟨f,hf⟩ : Y)
  have step (n) : (state (n+1)).val = g (state n) := by
    unfold state; rw [Function.iterate_succ_apply']
  refine ⟨fun n => (state n).val,fun n => p (state n),fun n => c (state n),
    rfl,fun n => (state n).prop,fun n => (h (state n)).1,
    fun n => (h (state n)).2.2.1,fun n => (h (state n)).2.2.2.2.1,
    ?_,?_,?_,cost_nonneg _ _ _ _,(scale_pos _ _ _ _ _).le⟩
  · intro n t γ j hj
    obtain ⟨hp,hg,_,_,_,heq,_⟩ := h (state n)
    have hv := heq t γ j hj
    rw [add_transform_deriv hp hg hb,← ((state n).prop.fast t).jet_eq (node_re γ)] at hv
    simp only [step]; exact hv
  · intro n j
    rw [← hscale]
    exact (h (state n)).2.2.2.2.2.2.1 j
  · intro n j
    simp only [step,← show H/δ-A = -buffer (oneCost a B C D) from hdrop]
    exact (h (state n)).2.2.2.2.2.2.2 j

end PositiveInterpolation.Window
