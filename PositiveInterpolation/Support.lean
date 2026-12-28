import PositiveInterpolation.Interpolation

noncomputable section
namespace PositiveInterpolation.Window
open Strip Real
open scoped ContDiff

/-- A uniform bound on all derivatives of order at most j, in the
weighted sup norm. This formulation does not require attaining a maximum. -/
def Within (g : ℝ → ℝ) (a : ℝ) (j : ℕ) (K : ℝ) :=
  ∀ i ≤ j, ∀ x, exp (a*|x|) * ‖iteratedDeriv i g x‖ ≤ K

def envelope (c : ℕ → ℝ) (j : ℕ) := ∑ i ∈ Finset.range (j+1), |c i|

private theorem collect {g : ℝ → ℝ} {q e : ℝ} {c N : ℕ → ℝ} {l : ℕ → ℕ}
    (hn : ∀ i, 0 ≤ N i) (hm : Monotone N) (hl : Monotone l)
    (h : ∀ i x, exp (q*|x|) * ‖iteratedDeriv i g x‖ ≤ c i * exp e * N (l i))
    (j : ℕ) : Within g q j (envelope c j * exp e * N (l j)) := by
  intro i hi x
  apply (h i x).trans
  have hc : |c i| ≤ envelope c j :=
    Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  exact mul_le_mul (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hc) (exp_pos _).le)
    (hm (hl hi)) (hn _) (mul_nonneg ((abs_nonneg _).trans hc) (exp_pos _).le)

theorem fast_of_within_add {a B K L : ℝ} {p g : ℝ → ℝ}
    (ha : 0 < a) (hb : a < B) (hp : Continuous p) (hg : Continuous g)
    (h : Within p B 0 K) (h' : Within g a 0 L) :
    Fast (asC (p+g)) a (|K|+|L|) := by
  refine ⟨ha,by positivity,Complex.continuous_ofReal.comp (hp.add hg),?_⟩
  intro x
  rw [asC,Complex.norm_real,← Real.norm_eq_abs,Pi.add_apply,exp_neg,← div_eq_mul_inv,
    le_div_iff₀ (exp_pos _),mul_comm]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (exp_pos _).le).trans
  rw [mul_add]
  have he := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb.le (abs_nonneg x))
  exact add_le_add ((mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans
    ((h 0 le_rfl x).trans (le_abs_self _))) ((h' 0 le_rfl x).trans (le_abs_self _))

/-- Constants depend on the strip parameters, the density bound d, and
the two constants R and M of Lemma 6.8. They do not use A, δ, f or J. -/
def stepConstant (a B C d R : ℝ) (M : ℕ) (j : ℕ) :=
  let b := rate a B C
  let k := multiplier b (Box.cost (a/2)) 2 R
  let Z := fun i => coeffD k i + prefactor b d i
  let W := leib (Classical.choose cut_bounds) Z
  let scale := fun i => normalize k * (1 + ibpConst a i) * ∑' n, decay n
  envelope (fun i => W i * scale (i+loss M a B C)) j +
    envelope (fun i => (Z i + W i) * scale (i-1)) j

variable {J : Type*} {f : J → ℝ → ℝ} {m : ℝ → ℕ} {N : ℕ → ℝ}
  {a B C A d δ R : ℝ} {M : ℕ} {E : Set ℝ}

theorem env_pos (c : ℕ → ℝ) (j : ℕ) : 0 ≤ envelope c j :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Lemma 6.11, including the common zero correction and both seminorm
bounds. All hypotheses concerning U and the levels come from (6.5) and 6.8. -/
theorem StripData.support (s : StripData m a (rate a B C) R M)
    (hδ : Nodes m d δ) (hb : a < B) (hc : 1 ≤ C) (hA : 1 ≤ A)
    (he : IsClosed E) (hr : room E C)
    (hn : ∀ j, 0 ≤ N j) (hf : ∀ t, Input (f t) a N) :
    let H := low (rate a B C) d
    let K := stepConstant a B C d R M
    ∃ (p g : J → ℝ → ℝ) (c : ℕ → ℝ), ∀ t,
      ContDiff ℝ ∞ (p t) ∧ ContDiff ℝ ∞ (g t) ∧
      (∀ x, 0 ≤ p t x) ∧ (∀ x, 0 ≤ g t x) ∧ tsupport (p t) ⊆ E ∧
      (∀ γ j, j < m γ →
        iteratedDeriv j (transform (asC (p t + g t))) (node γ) =
        iteratedDeriv j (transform (asC (f t))) (node γ) + if γ = 0 then (c j : ℂ) else 0) ∧
      (∀ j, Within (p t) B j (K j * exp (H/δ+(a+B)*C*A) * N (j+loss M a B C))) ∧
      (∀ j, Within (g t) a j (K j * exp (H/δ-A) * N (j-1))) := by
  intro H K
  let b := rate a B C
  let k := multiplier b (Box.cost (a/2)) 2 R
  let Z := fun i => coeffD k i + prefactor b d i
  let W := leib (Classical.choose cut_bounds) Z
  let scale := fun i => normalize k * (1 + ibpConst a i) * ∑' n, decay n
  let c₁ := fun i => W i * scale (i+loss M a B C)
  let c₂ := fun i => (Z i + W i) * scale (i-1)
  obtain ⟨p,g,c,h⟩ := s.contours.support hδ s.pos hb hc hA he hr hn hf
  refine ⟨p,g,c,fun t => ?_⟩
  obtain ⟨hp,hg,hp₀,hg₀,hs,hj,h₁,h₂⟩ := h t
  have keep (j) : Within (p t) B j (envelope c₁ j * exp (H/δ+(a+B)*C*A) * N (j+loss M a B C)) := by
    apply collect (l := fun i => i+loss M a B C) hn (hf t).mono (fun _ _ hij => Nat.add_le_add_right hij _)
    intro i x
    apply (h₁ i x).trans_eq
    change W i * exp (H/δ+(a+B)*C*A) * adjusted k (budgetN a N) (i+loss M a B C) * _ = _
    unfold c₁ scale adjusted budgetN; ring
  have drop (j) : Within (g t) a j (envelope c₂ j * exp (H/δ-A) * N (j-1)) := by
    apply collect (l := fun i => i-1) hn (hf t).mono (fun _ _ hij => Nat.sub_le_sub_right hij _)
    intro i x
    apply (h₂ i x).trans_eq
    change (Z i + W i) * exp (H/δ-A) * adjusted k (budgetN a N) (i-1) * _ = _
    unfold c₂ scale adjusted budgetN; ring
  refine ⟨hp,hg,hp₀,hg₀,hs,?_,?_,?_⟩
  · intro γ j hγ
    have hsum := fast_of_within_add s.pos hb hp.continuous hg.continuous (keep 0) (drop 0)
    have ht : Fast (asC (f t)) a (N 0) := by simpa using (hf t).fast 0
    rw [← hsum.jet_eq (node_re γ),← ht.jet_eq (node_re γ)]
    exact hj γ j hγ
  · intro j i hi x
    exact (keep j i hi x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (env_pos c₂ j)) (exp_pos _).le) (hn _))
  · intro j i hi x
    exact (drop j i hi x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (env_pos c₁ j)) (exp_pos _).le) (hn _))

end PositiveInterpolation.Window
