import PositiveInterpolation.Nodes

noncomputable section
namespace PositiveInterpolation
open Real MeasureTheory Finset
open scoped ContDiff

/-- The constant outside exp(H/δ) is independent of both δ and the nodes. -/
def prefactor (b D : ℝ) (j : ℕ) :=
  (∑ k ∈ range (j+1), |factor b k|) * (2 * exp (high b D))

theorem weighted_bound {a : ℕ → ℝ} {D δ b : ℝ}
    (hb : 0 < b) (d : Data a D δ) (j k : ℕ) (hkj : k ≤ j) (x : ℝ) :
    exp (b * |x|) * |iteratedDeriv k (q b (shifts a)) x| ≤
    prefactor b D j * exp (low b D / δ) := by
  have ht := deriv_bound hb (budget_bound hb d) k x
  have hu : factor b k ≤ ∑ i ∈ range (j+1), |factor b i| :=
    (le_abs_self _).trans (single_le_sum (f := fun i => |factor b i|)
      (fun i _ => abs_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hkj)))
  refine (mul_le_mul_of_nonneg_left ht (exp_pos _).le).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu
    (by positivity : 0 ≤ 2 * exp (low b D / δ + high b D) * exp (-(b*|x|))))
      (exp_pos _).le).trans ?_
  unfold prefactor
  rw [exp_add, exp_neg]
  have hx := (exp_pos (b*|x|)).ne'
  apply le_of_eq
  field_simp

/-- Positive majorant, Lemma 6.7. The Laplace integral exists throughout
the strip. Its analytic order at each nonzero node is at least its multiplicity. -/
theorem positive_majorant {m : ℝ → ℕ} {b D δ : ℝ} (hb : 0 < b) (d : Nodes m D δ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
      (∀ x, exp (-(b * |x|)) ≤ f x) ∧
      (∀ j k : ℕ, k ≤ j → ∀ x, exp (b * |x|) * |iteratedDeriv k f x| ≤
        prefactor b D j * exp (low b D / δ)) ∧
      (∀ z : ℂ, |z.re| < b → Integrable (weight f z) ∧ AnalyticAt ℂ (lap f) z) ∧
      (∀ γ : ℝ, γ ≠ 0 → (m γ : ℕ∞) ≤ analyticOrderAt (lap f) (γ * Complex.I)) := by
  obtain ⟨a, ha, hm⟩ := enumerate d
  have hc := budget_bound hb ha
  refine ⟨q b (shifts a), smooth hb hc, lower hb hc, weighted_bound hb ha,
    fun z hz => ⟨weight_int hb hc hz, lap_analytic hb hc hz⟩, ?_⟩
  intro γ hγ
  obtain ⟨n,hn⟩ := hm γ hγ
  exact (ENat.coe_le_coe.mpr hn).trans (zeros hb hc hγ n)

end PositiveInterpolation
