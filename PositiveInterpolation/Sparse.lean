import PositiveInterpolation.Lattice

/-! Definition 6.3 on the union of [4^n,2·4^n]. Combine these arbitrarily
long support gaps with pairs of frequencies having no uniform separation. -/
noncomputable section
namespace PositiveInterpolation.Window.Example
open Strip Real
open scoped Classical

def blocks := ⋃ n : ℕ, Set.Icc ((4:ℝ)^n) (2*4^n)

theorem blocks_closed : IsClosed blocks := by
  have hf : LocallyFinite (fun n : ℕ => Set.Icc ((4:ℝ)^n) (2*4^n)) := by
    intro x
    obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt x (by norm_num : (1:ℝ) < 4)
    refine ⟨Set.Iio (4^N),Iio_mem_nhds hN,(Set.finite_Iio N).subset ?_⟩
    rintro i ⟨y,hy,hy'⟩
    by_contra! hn
    exact (not_lt_of_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4)
      (le_of_not_gt hn)).trans hy.1)) hy'
  exact hf.isClosed_iUnion fun _ => isClosed_Icc

theorem blocks_gap (n : ℕ) :
    Disjoint (Set.Ioo (2*(4:ℝ)^n) (4^(n+1))) blocks := by
  refine Set.disjoint_left.mpr ?_
  intro x hx h
  obtain ⟨m,hm⟩ := Set.mem_iUnion.mp h
  rcases le_or_gt m n with he|he
  · exact hx.1.not_ge (hm.2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) he) (by norm_num)))
  · exact hx.2.not_ge ((pow_le_pow_right₀ (by norm_num) he).trans hm.1)

theorem blocks_room : roomAt blocks 5 0 := by
  intro L hL
  obtain ⟨n,h₁,h₂⟩ := exists_nat_pow_near hL (by norm_num : (1:ℝ) < 4)
  refine ⟨4^(n+1)+L/2,?_,fun x hx => Set.mem_iUnion.mpr ⟨n+1,?_,?_⟩⟩
  · rw [abs_le,pow_succ]; constructor <;> linarith [pow_pos (by norm_num : (0:ℝ) < 4) n]
  · linarith [hx.1]
  · linarith [hx.2]

def first (n : ℕ) : ℝ := n+1/4
def second (n : ℕ) : ℝ := first n + 1/(4*((n:ℝ)+1))
def closePair (x : ℝ) := ∃ n : ℕ, |x| = first n ∨ |x| = second n
def repeated (q : ℕ) (x : ℝ) := if closePair x then q else 0

theorem pair_range (n : ℕ) : (n:ℝ) < first n ∧ first n < second n ∧ second n < n+1 := by
  have hp : 0 < 1/(4*((n:ℝ)+1)) := by positivity
  have hl : 1/(4*((n:ℝ)+1)) ≤ (1:ℝ)/4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  unfold second first
  exact ⟨by linarith, by linarith, by linarith⟩

theorem no_separation {ε : ℝ} (hε : 0 < ε) :
    ∃ x y, closePair x ∧ closePair y ∧ 0 < x ∧ x < y ∧ y-x < ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  obtain ⟨h₁,h₂,_⟩ := pair_range n
  have hx := (Nat.cast_nonneg (α := ℝ) n).trans_lt h₁
  refine ⟨first n,second n,⟨n,.inl (abs_of_pos hx)⟩,⟨n,.inr (abs_of_pos (hx.trans h₂))⟩,
    hx,h₂,?_⟩
  rw [second,add_sub_cancel_left,div_lt_iff₀ (by positivity)]
  nlinarith [(div_lt_iff₀ hε).mp hn]

theorem pair_nodes {q : ℕ} (hq : 0 < q) : Nodes (repeated q) (4*q) (1/4) := by
  have hcount : Census (repeated q) (4*q) := by
    apply two_per_cell hq closePair (fun x => by simp [closePair])
    intro n
    refine ⟨first n,second n,?_⟩
    rintro x h₁ h₂ ⟨i,hi⟩
    rw [abs_of_nonneg ((Nat.cast_nonneg n).trans h₁)] at hi
    obtain ⟨h₃,h₄,h₅⟩ := pair_range i
    have hi₁ : n < i+1 := by
      have : (n:ℝ) < i+1 := by rcases hi with h|h <;> linarith
      exact_mod_cast this
    have hi₂ : i < n+1 := by
      have : (i:ℝ) < n+1 := by rcases hi with h|h <;> linarith
      exact_mod_cast this
    obtain rfl : i = n := by omega
    exact hi
  apply hcount.with_gap (by norm_num)
  intro x hx hn
  obtain ⟨n,h⟩ : closePair x := by
    by_contra he
    exact hn (if_neg he)
  rw [abs_of_pos hx] at h
  have hh : 1/4 ≤ first n := le_add_of_nonneg_left (Nat.cast_nonneg _)
  rcases h with rfl|rfl
  · exact hh
  · exact hh.trans (pair_range n).2.1.le

/-- No zero node. The output matches every specified derivative exactly
on both sides of zero, with a bound independent of the small pair gaps. -/
theorem sparse_interpolation {J : Type*} {f : J → ℝ → ℝ} {a B : ℝ}
    {q : ℕ} (hq : 0 < q) (hb : a < B) (hf : Decays a f) :
    ∃ P : J → ℝ → ℝ, Decays B P ∧ (∀ t x, 0 ≤ P t x) ∧
      (∀ t, tsupport (P t) ⊆ blocks) ∧
      (∀ t γ, closePair γ → ∀ j, j < q →
        iteratedDeriv j (transform (asC (P t)) - transform (asC (f t))) (node γ) = 0) ∧
      (∀ j, seminorm B P j ≤
        constant64 a B 5 (4*q) j * exp (growth a B 5 (4*q) / (1/4)) *
        seminorm a f (j + loss64 a B 5 (4*q))) := by
  obtain ⟨P,c,hP,hpos,hs,hj,he⟩ :=
    theorem64 (pair_nodes hq) hf.pos hb (by norm_num) blocks_closed blocks_room hf
  refine ⟨P,hP,hpos,hs,?_,by simpa using he⟩
  intro t γ hγ j h
  have hn : γ ≠ 0 := by
    obtain ⟨n,hn⟩ := hγ
    obtain ⟨h₁,h₂,_⟩ := pair_range n
    have hp := (Nat.cast_nonneg (α := ℝ) n).trans_lt h₁
    apply abs_pos.mp
    rcases hn with e|e <;> rw [e] <;> linarith
  simpa only [if_neg hn] using hj t γ j (by simpa [repeated,hγ] using h)

end PositiveInterpolation.Window.Example
