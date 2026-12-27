import PositiveInterpolation.Decay
import PositiveInterpolation.Link

noncomputable section
namespace PositiveInterpolation.Window
open MeasureTheory Strip Real Filter Topology Set
open scoped ContDiff

/-- Data independent of the function to be interpolated. The Cauchy laws
are required only for functions holomorphic throughout the strip. -/
structure Contours (m : ℝ → ℕ) (a b P D R : ℝ) (M : ℕ) where
  S : ℤ → Set ℂ
  L : ∀ n, Boundary (S n) P
  U : ℂ → ℂ
  bounds : ∀ n, Control (S n) U 0 n M a b D R 0
  narrow : ∀ n w, w ∈ S n → |w.re| ≤ a/2
  order : ∀ γ, 0 < m γ → (m γ : ℕ∞) ≤ analyticOrderAt U (node γ)
  owner : ℝ → ℤ
  inside : ∀ γ, 0 < m γ → ∀ F, DifferentiableOn ℂ F (band a) →
    cauchy (L (owner γ)) F =ᶠ[𝓝 (node γ)] F
  outside : ∀ γ, 0 < m γ → ∀ n, n ≠ owner γ → ∀ F, DifferentiableOn ℂ F (band a) →
    cauchy (L n) F =ᶠ[𝓝 (node γ)] 0

variable {J : Type*} {f : J → ℝ → ℝ} {m : ℝ → ℕ}
  {a b P D R : ℝ} {M : ℕ} {N : ℕ → ℝ}

def values (f : J → ℝ → ℝ) (S : Set ℂ) : Set ℝ :=
  insert 0 {x | ∃ t w, w ∈ S ∧ ‖transform (asC (f t)) w‖ = x}

def budgetN (a : ℝ) (N : ℕ → ℝ) (l : ℕ) := (1 + ibpConst a l) * N l

theorem budget_le (hn : ∀ j, 0 ≤ N j) (j : ℕ) : N j ≤ budgetN a N j := by
  have h : 0 ≤ ibpConst a j := mul_nonneg (by positivity) (integral_nonneg fun _ => (exp_pos _).le)
  unfold budgetN; nlinarith [hn j]

theorem datum_diff {g : ℝ → ℝ} (hg : Input g a N) (n : ℤ) (u : ℝ) :
    DifferentiableOn ℂ (datum n u (transform (asC g))) (band a) := by
  have hf : Fast (asC g) a (N 0) := by simpa using hg.fast 0
  have hh : DifferentiableOn ℂ (transform (asC g)) (band a) :=
    fun _ hz => (hf.derivative_full hz).differentiableAt.differentiableWithinAt
  unfold datum G
  apply DifferentiableOn.mul
  · exact DifferentiableOn.mul (by fun_prop) hh
  · exact DifferentiableOn.inv (by fun_prop) (fun _ _ => Complex.exp_ne_zero _)

def Contours.family (c : Contours m a b P D R M)
    (hn : ∀ j, 0 ≤ N j) (hf : ∀ t, Input (f t) a N) :
    Family f m a b P D R M (budgetN a N) := by
  have hn' (j) : 0 ≤ budgetN a N j := (hn j).trans (budget_le hn j)
  have ub (j n) : budgetN a N j / r n ^ j ∈ upperBounds (values f (c.S n)) := by
    rintro x (rfl | ⟨t,w,hw,rfl⟩)
    · exact div_nonneg (hn' j) (pow_nonneg (rp n).le j)
    apply ((hf t).estimate (c.narrow n w hw) n ((c.bounds n).loc w hw).2 j).trans
    exact div_le_div_of_nonneg_right (by unfold budgetN; linarith [hn j]) (pow_nonneg (rp n).le j)
  have bd (n) : BddAbove (values f (c.S n)) := ⟨_,ub 0 n⟩
  have nn (n) : 0 ≤ sSup (values f (c.S n)) := le_csSup (bd n) (mem_insert _ _)
  refine ⟨c.S,c.U,c.L,fun n => sSup (values f (c.S n)),hn',nn,
    fun j n => csSup_le ⟨0,mem_insert _ _⟩ (ub j n),?_,c.order,c.owner,?_,?_⟩
  · intro n t
    have h := c.bounds n
    exact ⟨h.pos,h.wide,h.closed,h.loc,h.reg,h.derivative,h.avoids,h.inverse,
      fun w hw => le_csSup (bd n) (Or.inr ⟨t,w,hw,rfl⟩),
      h.constants.1,h.constants.2.1,nn n⟩
  · exact fun γ hγ t u => c.inside γ hγ _ (datum_diff (hf t) _ u)
  · intro γ hγ n hne t u
    rw [show datum n u 0 = 0 by funext w; simp [datum]]
    exact c.outside γ hγ n hne _ (datum_diff (hf t) n u)

/-- From strip and contour data to the two positive functions, with no
packet estimates or integration-by-parts estimates as hypotheses. -/
theorem Contours.support {B C A d δ : ℝ} {E : Set ℝ}
    (c : Contours m a (rate a B C) P D R M)
    (hδ : Nodes m d δ) (ha : 0 < a) (hb : a < B) (hc : 1 ≤ C) (hA : 1 ≤ A)
    (he : IsClosed E) (hr : room E C)
    (hn : ∀ j, 0 ≤ N j) (hf : ∀ t, Input (f t) a N) :
    let b := rate a B C
    let k := multiplier b P D R
    let T := Classical.choose cut_bounds
    let H := low b d / δ
    let Z := fun j => coeffD k j + prefactor b d j
    ∃ (P g : J → ℝ → ℝ) (c : ℕ → ℝ), ∀ t,
      ContDiff ℝ ∞ (P t) ∧ ContDiff ℝ ∞ (g t) ∧
      (∀ x, 0 ≤ P t x) ∧ (∀ x, 0 ≤ g t x) ∧ tsupport (P t) ⊆ E ∧
      (∀ γ j, j < m γ →
        jet j (node γ) (asC (P t + g t)) =
        jet j (node γ) (asC (f t)) + if γ = 0 then (c j : ℂ) else 0) ∧
      (∀ j x, exp (B*|x|) * ‖iteratedDeriv j (P t) x‖ ≤
        leib T Z j * exp (H+(a+B)*C*A) * adjusted k (budgetN a N) (j+loss M a B C) * ∑' n, decay n) ∧
      (∀ j x, exp (a*|x|) * ‖iteratedDeriv j (g t) x‖ ≤
        (Z j + leib T Z j) * exp (H-A) * adjusted k (budgetN a N) (j-1) * ∑' n, decay n) := by
  have ht : good (Classical.choose cut_bounds) := Classical.choose_spec cut_bounds
  apply support_step f hδ ha hb hc hA he hr ht _ ((c.family hn hf).packets ha hb hc hA)
  intro t
  have h : Fast (asC (f t)) a (N 0) := by simpa using (hf t).fast 0
  have hle : N 0 ≤ adjusted (multiplier (rate a B C) P D R) (budgetN a N) 0 :=
    (budget_le hn 0).trans (le_mul_of_one_le_left ((hn 0).trans (budget_le hn 0)) (norm_ge _))
  exact ⟨ha, h.pos.trans hle, h.cont,
    fun x => (h.bound x).trans (mul_le_mul_of_nonneg_right hle (exp_pos _).le)⟩

end PositiveInterpolation.Window
