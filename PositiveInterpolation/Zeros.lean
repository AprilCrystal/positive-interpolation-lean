import PositiveInterpolation.Laplace

noncomputable section
namespace PositiveInterpolation
open Real Filter Topology

/-- The value at zero pads a finite node list with identity operations. -/
def shifts (a : ℕ → ℝ) (i : ℕ) := π / (2 * a i)

def copies (a : ℕ → ℝ) (γ : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, if a i = |γ| then 1 else 0

variable {a : ℕ → ℝ} {b B γ : ℝ}

theorem zeros (hb : 0 < b) (hc : ∀ n, budget b (shifts a) n ≤ B) (hγ : γ ≠ 0) (n : ℕ) :
    (copies a γ n : ℕ∞) ≤ analyticOrderAt (lap (q b (shifts a))) (γ * Complex.I) := by
  induction n generalizing a with
  | zero => simp [copies]
  | succ n ih =>
    let t := fun k => a (k+1)
    let z := (γ : ℂ) * Complex.I
    let M := mult b (shifts a 0)
    let F := lap (q b (shifts t))
    have hz : |z.re| < b := by simpa [z]
    have ht : ∀ n, budget b (shifts t) n ≤ B := tail_budget hc
    have eq : lap (q b (shifts a)) =ᶠ[𝓝 z] M * F := by
      rw [q_step hb hc]
      filter_upwards [(isOpen_lt Complex.continuous_re.abs (continuous_const (y := b))).mem_nhds hz]
        with w hw
      exact lap_step (weight_int hb ht hw) _
    have hm : AnalyticAt ℂ M z := by
      unfold M mult
      exact analyticAt_const.mul (Complex.analyticAt_cosh.comp
        (analyticAt_id.mul analyticAt_const))
    have hf : AnalyticAt ℂ F z := lap_analytic hb ht hz
    have hm' : ((if a 0 = |γ| then 1 else 0 : ℕ) : ℕ∞) ≤ analyticOrderAt M z := by
      split
      next he =>
        rw [Nat.cast_one, ENat.one_le_iff_ne_zero, hm.analyticOrderAt_ne_zero]
        unfold M shifts z
        rw [he]
        exact mult_zero hγ
      next => simp
    have he : copies a γ (n+1) = copies t γ n + (if a 0 = |γ| then 1 else 0) := by
      unfold copies
      rw [Finset.sum_range_succ']
    rw [analyticOrderAt_congr eq, analyticOrderAt_mul hm hf, he, Nat.cast_add, add_comm]
    exact add_le_add hm' (ih ht)

end PositiveInterpolation
