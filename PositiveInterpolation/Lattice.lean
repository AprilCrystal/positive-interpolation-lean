import PositiveInterpolation.Theorem64

/-! An infinite model. The integer lattice has a node of multiplicity k
at every integer, including zero. The support may start at any T. -/
noncomputable section
namespace PositiveInterpolation.Window
open Strip Real

theorem roomAt_Ici (T : ℝ) : roomAt (Set.Ici T) 1 T := by
  intro L hL
  refine ⟨T+L/2,?_,fun x hx => ?_⟩
  · rw [add_sub_cancel_left,abs_of_nonneg (by linarith : 0 ≤ L/2)]
    linarith
  · exact (show T ≤ T+L/2-L/2 by linarith).trans hx.1

theorem roomAt_Iic (T : ℝ) : roomAt (Set.Iic T) 1 T := by
  intro L hL
  refine ⟨T-L/2,?_,fun x hx => ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · exact hx.2.trans (by linarith)

namespace Example
open Finset
open scoped Classical

/-- Two points per integer cell, both with multiplicity k. -/
theorem two_per_cell {k : ℕ} (hk : 0 < k) (p : ℝ → Prop)
    (hs : ∀ x, p (-x) ↔ p x)
    (hc : ∀ n : ℕ, ∃ u v : ℝ, ∀ x : ℝ, n ≤ x → x ≤ n+1 → p x → x = u ∨ x = v) :
    Census (fun x => if p x then k else 0) (4*k) := by
  refine ⟨by positivity,fun x => by simp only [hs],?_⟩
  intro n s h
  obtain ⟨u,v,hc⟩ := hc n
  have ht : s.filter p ⊆ {u,v} := by
    intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    simpa using hc x (h x hx).1 (h x hx).2 hp
  have ht2 : (s.filter p).card ≤ 2 :=
    (card_le_card ht).trans ((card_insert_le _ _).trans (by simp))
  have hf : (∑ x ∈ s, if p x then k else 0) ≤ 2*k := by
    rw [← sum_filter,sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ht2
  have hl : 1/2 ≤ log (2+(n:ℝ)) := by simpa [r] using half_log (n:ℤ)
  apply (Nat.cast_le.mpr hf).trans
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) k)]

def lattice (k : ℕ) (x : ℝ) := if ∃ z : ℤ, (z : ℝ) = x then k else 0

@[simp] theorem lattice_int (k : ℕ) (z : ℤ) : lattice k z = k :=
  if_pos ⟨z,rfl⟩

theorem lattice_nodes {k : ℕ} (hk : 0 < k) : Nodes (lattice k) (4*k) 1 := by
  have hcount : Census (lattice k) (4*k) := by
    apply two_per_cell hk (fun x => ∃ z : ℤ, (z:ℝ) = x)
    · intro x
      constructor <;> rintro ⟨z,hz⟩ <;> exact ⟨-z,by simp [hz]⟩
    intro n
    refine ⟨n,n+1,?_⟩
    rintro x h₁ h₂ ⟨z,rfl⟩
    have lo : (n:ℤ) ≤ z := by exact_mod_cast h₁
    have hi : z ≤ (n:ℤ)+1 := by exact_mod_cast h₂
    rcases (show z = n ∨ z = (n:ℤ)+1 by omega) with rfl|rfl <;> simp
  apply hcount.with_gap zero_lt_one
  intro x hx hn
  obtain ⟨z,rfl⟩ : ∃ z : ℤ, (z:ℝ) = x := by
    by_contra he
    exact hn (if_neg he)
  have hz : 0 < z := by exact_mod_cast hx
  exact_mod_cast (show 1 ≤ z by omega)

/-- Simultaneous interpolation of all integer frequencies on a shifted
ray. For nonzero integers all k entries match without any correction. -/
theorem lattice_half_line {J : Type*} {f : J → ℝ → ℝ} {a B : ℝ}
    {k : ℕ} (hk : 0 < k) (T : ℝ) (hb : a < B) (hf : Decays a f) :
    ∃ (P : J → ℝ → ℝ) (c : ℕ → ℝ), Decays B P ∧
      (∀ t x, 0 ≤ P t x) ∧ (∀ t, tsupport (P t) ⊆ Set.Ici T) ∧
      (∀ t (n : ℤ) j, j < k →
        iteratedDeriv j (transform (asC (P t)) - transform (asC (f t))) (node n) =
          if n = 0 then (c j : ℂ) else 0) ∧
      (∀ j, seminorm B (recenter T P) j ≤
        constant64 a B 1 (4*k) j * exp (growth a B 1 (4*k)) * exp (a*|T|) *
        seminorm a f (j + loss64 a B 1 (4*k))) := by
  obtain ⟨P,c,hP,hpos,hs,hj,he⟩ :=
    theorem64 (lattice_nodes hk) hf.pos hb le_rfl isClosed_Ici (roomAt_Ici T) hf
  refine ⟨P,c,hP,hpos,hs,?_,by simpa using he⟩
  intro t n j h
  simpa using hj t n j (by simpa using h)

end Example
end PositiveInterpolation.Window
