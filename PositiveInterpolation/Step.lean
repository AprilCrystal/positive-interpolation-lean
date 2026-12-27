import PositiveInterpolation.Partition

noncomputable section
namespace PositiveInterpolation.Window
open Real Filter Topology
open scoped ContDiff

def room (E : Set ℝ) (C : ℝ) :=
  ∀ L : ℝ, 1 ≤ L → ∃ u : ℝ, |u| ≤ C*L ∧ ∀ x : ℝ, |x-u| ≤ L/2 → x ∈ E

def centers (E : Set ℝ) (C A : ℝ) (M : ℕ) (u : ℤ → ℝ) :=
  ∀ n, |u n| ≤ C*width M A n ∧ ∀ x : ℝ, |x-u n| ≤ width M A n/2 → x ∈ E

variable {a B C A H : ℝ} {M : ℕ} {p : ℤ → ℝ → ℝ} {u : ℤ → ℝ}
  {N D T : ℕ → ℝ} {E : Set ℝ}

theorem choose_centers (h : room E C) (ha : 1 ≤ A) (M : ℕ) :
    ∃ u, centers E C A M u := by
  choose u hu using fun n => h _ (width_one ha M n)
  exact ⟨u, hu⟩

/-- Every estimate is uniform in the label. The functions below are defined by
the same cutoff on every label, so the sum identity is pointwise exact. -/
def retained (p : ℤ → ℝ → ℝ) (u : ℤ → ℝ) (A : ℝ) (M : ℕ) := total (keep p u A M)
def remainder (p : ℤ → ℝ → ℝ) (u : ℤ → ℝ) (A : ℝ) (M : ℕ) := total (tail p u A M)

theorem one_step (h : Prepared p u a B C A H M N D) (ht : good T)
    (he : IsClosed E) (hu : centers E C A M u) :
    let P := retained p u A M
    let f := remainder p u A M
    ContDiff ℝ ∞ P ∧ ContDiff ℝ ∞ f ∧
    (∀ x, 0 ≤ P x) ∧ (∀ x, 0 ≤ f x) ∧ tsupport P ⊆ E ∧
    (P + f = total p) ∧
    (∀ j x, exp (B*|x|) * ‖iteratedDeriv j P x‖ ≤
      leib T D j * exp (H+(a+B)*C*A) * N (j+loss M a B C) * ∑' n, decay n) ∧
    (∀ j x, exp (a*|x|) * ‖iteratedDeriv j f x‖ ≤
      (D j + leib T D j) * exp (H-A) * N (j-1) * ∑' n, decay n) := by
  have pr := h.kept ht
  have fr := h.discarded ht
  refine ⟨pr.regular, fr.regular, ?_, ?_, ?_, ?_, pr.bound, fr.bound⟩
  · intro x
    exact tsum_nonneg fun n => mul_nonneg base.nonneg (h.pos n x)
  · intro x
    exact tsum_nonneg fun n => sub_nonneg.mpr
      (mul_le_of_le_one_left (h.pos n x) base.le_one)
  · apply closure_minimal _ he
    intro x hx
    by_contra hn
    apply hx
    change total (keep p u A M) x = 0
    unfold total
    refine (tsum_congr (g := fun _ : ℤ => (0:ℝ)) ?_).trans (by simp)
    intro n
    have hi : width M A n / 2 ≤ |x-u n| :=
      (lt_of_not_ge fun e => hn ((hu n).2 x e)).le
    simp [keep, cut_zero (width_one h.hA M n) hi]
  · funext x
    change total (keep p u A M) x + total (tail p u A M) x = _
    unfold total
    rw [← (pr.sum x).tsum_add (fr.sum x)]
    apply tsum_congr
    intro n
    simp [tail]

end PositiveInterpolation.Window
