import PositiveInterpolation.Grid
import PositiveInterpolation.Levels
import PositiveInterpolation.Mass

noncomputable section
namespace PositiveInterpolation.Window.Grid
open Real Finset

/-- Only frequencies from one unit interval are charged to the selected height. -/
def toll (n : ℤ) (y x : ℝ) :=
  if (n:ℝ) ≤ x ∧ x ≤ n+1 then |y-x| else 1

theorem toll_nonneg (n : ℤ) (y x : ℝ) : 0 ≤ toll n y x := by
  unfold toll; split <;> positivity

theorem toll_le {n : ℤ} {y : ℝ} (hl : (n:ℝ) ≤ y) (hu : y ≤ n+1) (x : ℝ) :
    toll n y x ≤ 1 := by
  unfold toll; split
  · next h => exact abs_le.mpr (by constructor <;> linarith [h.1,h.2])
  · exact le_rfl

variable {m : ℝ → ℕ} {D : ℝ}

/-- Dropping factors in [0,1] only increases the product. This is why a
single choice of the cut works for every finite truncation of (6.5). -/
theorem subset_cost (h : Census m D) (n : ℤ) (s : Finset ℝ)
    {y : ℝ} (hl : (n:ℝ) ≤ y) (hu : y ≤ n+1) :
    ∏ x ∈ (h.finite n).toFinset, |y-x|^m x ≤ ∏ x ∈ s, toll n y x ^ m x := by
  classical
  let t := (h.finite n).toFinset
  let f := fun x => toll n y x ^ m x
  have he (x) (hx : x ∈ t) : toll n y x = |y-x| := by
    have h₁ := (h.finite n).mem_toFinset.mp hx
    exact if_pos ⟨h₁.1,h₁.2.1⟩
  have hprod : (∏ x ∈ s, f x) = ∏ x ∈ t, if x ∈ s then f x else 1 := by
    rw [← prod_filter]
    symm
    apply prod_subset (fun _ hx => (mem_filter.mp hx).2)
    intro x hx hnot
    by_cases hm : m x = 0
    · simp [f,hm]
    have hn : ¬ ((n:ℝ) ≤ x ∧ x ≤ n+1) := fun hi => hnot (mem_filter.mpr
      ⟨(h.finite n).mem_toFinset.mpr ⟨hi.1,hi.2,Nat.pos_of_ne_zero hm⟩, hx⟩)
    simp [f,toll,hn]
  refine le_trans ?_ hprod.symm.le
  apply prod_le_prod (fun _ _ => by positivity)
  intro x hx
  rw [← he x hx]
  split
  · exact le_rfl
  · exact pow_le_one₀ (toll_nonneg _ _ _) (toll_le hl hu _)

def Chosen (m : ℝ → ℕ) (D : ℝ) (n : ℤ) (y : ℝ) :=
  (n:ℝ)+1/4 ≤ y ∧ y ≤ n+1/2 ∧
  ∀ s : Finset ℝ, 1 ≤ exp ((lossRate * D) * log (r n)) * ∏ x ∈ s, toll n y x ^ m x

theorem choose_height (h : Census m D) (n : ℤ) : ∃ y, Chosen m D n y := by
  classical
  let t := (h.finite n).toFinset
  obtain ⟨y,hl,hu,he⟩ := distances t m ((n:ℝ)+1/4)
  have hn := h.unit n t (by
    intro x hx
    have ht := (h.finite n).mem_toFinset.mp hx
    exact ⟨ht.1,ht.2.1⟩)
  refine ⟨y,hl,by linarith,fun s => he.trans ?_⟩
  apply mul_le_mul _ (subset_cost h n s (by linarith) (by linarith))
    (prod_nonneg fun _ _ => by positivity) (exp_pos _).le
  rw [exp_le_exp,mul_assoc]
  exact mul_le_mul_of_nonneg_left hn loss_pos.le

theorem choose_levels (h : Census m D) :
    ∃ s : Levels, ∀ n, Chosen m D n (s.h n) := by
  choose y hy using choose_height h
  exact ⟨⟨y,fun n => by linarith [(hy n).1],fun n => (hy n).2.1⟩,hy⟩

end PositiveInterpolation.Window.Grid
