import PositiveInterpolation.EdgeProduct

/-! The general StripData instance. In particular, R in StripData
(the implied constant of 6.8) can be set to one by rounding the exponent up. -/
noncomputable section
namespace PositiveInterpolation.Window
open Real Grid Paired Strip

def contourDegree (a b D : ℝ) := ⌈2 * exponent a b D⌉₊

private theorem log_next (n : ℤ) : log (r (n+1)) ≤ 2 * log (r n) := by
  have hr : r (n+1) ≤ r n ^ 2 := by
    unfold r
    push_cast
    have ht := abs_add_le (n:ℝ) 1
    rw [abs_one] at ht
    nlinarith [abs_nonneg (n:ℝ)]
  simpa [Real.log_pow] using Real.log_le_log (rp _) hr

variable {a b D : ℝ} {m : ℝ → ℕ}

/-- Pass from either adjacent cut to the power of r n used for the box. -/
private theorem round_up (hb : 0 < b) (hD : 0 < D) (a : ℝ)
    {n j : ℤ} (hj : j = n ∨ j = n+1) :
    exp (exponent a b D * log (r j)) ≤ r n ^ contourDegree a b D := by
  have h₁ : log (r j) ≤ 2*log (r n) := by
    rcases hj with rfl|rfl
    · linarith [half_log j]
    · exact log_next _
  have h₂ := mul_le_mul_of_nonneg_left h₁ (exponent_nonneg hb hD a)
  have h₃ := mul_le_mul_of_nonneg_right (Nat.le_ceil (2 * exponent a b D)) (log_nonneg (r_one n))
  calc
    _ ≤ exp ((contourDegree a b D:ℝ) * log (r n)) := by
      rw [exp_le_exp,contourDegree]; linarith
    _ = _ := by rw [exp_nat_mul,exp_log (rp n)]

theorem rim_lower (ha : 0 < a) (hb : a < b) (d : Census m D)
    (s : Levels) (hs : ∀ n, Chosen m D n (s.h n)) (n : ℤ) (z : ℂ)
    (hz : z ∈ (s.box ha n).rim) :
    1 ≤ r n ^ contourDegree a b D * ‖product m b z‖ := by
  have hw := s.loc ha n z hz.1
  have hp := ha.trans hb
  have hz' := widen hp (show |z.re| ≤ b+1 by linarith [hw.1])
  have applyEdge (j : ℤ) (hj : j = n ∨ j = n+1) (ht : |z.im-j| ≤ 2)
      (he : a/2 ≤ |z.re| ∨ z.im = s.h j) :
      1 ≤ r n ^ contourDegree a b D * ‖product m b z‖ :=
    (edge_bound d ha hp hz' ht (hs j) he).trans
      (mul_le_mul_of_nonneg_right (round_up hp d.density a hj) (norm_nonneg _))
  by_cases hr : a/2 ≤ |z.re|
  · exact applyEdge n (.inl rfl) hw.2 (.inl hr)
  by_cases he : z.im = s.h n
  · exact applyEdge n (.inl rfl) hw.2 (.inr he)
  have ht : z.im = s.h (n+1) := by
    have hy := (Complex.mem_reProdIm.mp hz.1).2
    change s.h n ≤ z.im ∧ z.im ≤ s.h (n+1) at hy
    by_contra hn
    exact hz.2 (Complex.mem_reProdIm.mpr ⟨abs_lt.mp (lt_of_not_ge hr),
      lt_of_le_of_ne hy.1 (Ne.symm he),lt_of_le_of_ne hy.2 hn⟩)
  apply applyEdge (n+1) (.inr rfl) _ (.inr ht)
  rw [ht,abs_le]
  constructor <;> linarith [s.low (n+1),s.high (n+1)]

/-- Lemma 6.8 with the actual product of (6.5). The same heights work
for all a,b, and the polynomial degree is independent of the gap at zero. -/
theorem lemma68 (d : Census m D) :
    ∃ s : Levels, (∀ n, Chosen m D n (s.h n)) ∧
      ∀ a b : ℝ, ∀ ha : 0 < a, a < b → ∀ n z, z ∈ (s.box ha n).rim →
        1 ≤ r n ^ contourDegree a b D * ‖product m b z‖ := by
  obtain ⟨s,hs⟩ := choose_levels d
  exact ⟨s,hs,fun _ _ ha hb => rim_lower ha hb d s hs⟩

/-- Discharge every upstream hypothesis of Lemmas 6.10 and 6.11. -/
def standardStrip (d : Census m D) (ha : 0 < a) (hb : a < b) :
    StripData m a b 1 (contourDegree a b D) where
  levels := (lemma68 d).choose
  U := product m b
  pos := ha
  wide := hb
  nonneg := zero_le_one
  hol := (regular (ha.trans hb) (weight_summable d 0)).mono
    (fun _ hz => widen (ha.trans hb) (le_of_lt hz))
  bounded _ hz := bounded (ha.trans hb) (weight_summable d 0) (widen (ha.trans hb) (le_of_lt hz))
  order γ _ := (exact_order (ha.trans hb) d γ).ge
  lower := by
    intro n w hw
    rw [one_mul]
    exact (lemma68 d).choose_spec.2 a b ha hb n w hw

end PositiveInterpolation.Window
