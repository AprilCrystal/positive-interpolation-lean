import PositiveInterpolation.Scales

/-! The triangular recurrence in the proof of Theorem 6.4. A single
geometric rate works at every order. No uniform bound on K j is needed. -/
noncomputable section
namespace PositiveInterpolation.Window
open Real

def buffer (K : ℕ → ℝ) := 1 + 2*K 0

def cascade (K : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => 1 + 2*K (j+1)*cascade K j

variable {K : ℕ → ℝ}
theorem contract_zero (K : ℕ → ℝ) : K 0 * exp (-buffer K) ≤ 1/2 := by
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  have h := add_one_le_exp (buffer K)
  unfold buffer at *; linarith

theorem cascade_one (hk : ∀ j, 0 ≤ K j) (j : ℕ) : 1 ≤ cascade K j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [cascade]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (hk _))
      (zero_le_one.trans ih))

/-- Since one derivative is gained on the remainder, a contraction at
order zero propagates to all orders with just a finite prefactor. -/
theorem triangular {N : ℕ → ℕ → ℝ} (hk : ∀ j, 0 ≤ K j)
    (hn : ∀ n j, 0 ≤ N n j) (hm : Monotone (N 0))
    (hs : ∀ n j, N (n+1) j ≤ K j * exp (-buffer K) * N n (j-1)) (j n : ℕ) :
    N n j ≤ (1/2:ℝ)^n * (cascade K j * N 0 j) := by
  induction j generalizing n with
  | zero =>
    induction n with
    | zero => simp [cascade]
    | succ n ih =>
      apply (hs n 0).trans
      rw [Nat.zero_sub,pow_succ,show ((1/2:ℝ)^n * (1/2)) * (cascade K 0 * N 0 0) =
        (1/2:ℝ) * ((1/2:ℝ)^n * (cascade K 0 * N 0 0)) by ring]
      exact mul_le_mul (contract_zero K) ih (hn n 0) (by norm_num)
  | succ j ih =>
    cases n with
    | zero =>
      rw [pow_zero,one_mul]
      exact le_mul_of_one_le_left (hn _ _) (cascade_one hk _)
    | succ n =>
      have hk' := hk (j+1)
      have hc := zero_le_one.trans (cascade_one hk j)
      have hbuf : exp (-buffer K) ≤ 1 := by
        rw [exp_le_one_iff]; unfold buffer; linarith [hk 0]
      apply (hs n (j+1)).trans
      rw [Nat.add_sub_cancel]
      calc
        _ ≤ K (j+1) * ((1/2:ℝ)^n * (cascade K j * N 0 (j+1))) :=
          mul_le_mul (mul_le_of_le_one_right hk' hbuf)
            ((ih n).trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hm (Nat.le_succ j)) hc) (by positivity))) (hn _ _) hk'
        _ = (1/2:ℝ)^(n+1) * ((2*K (j+1)*cascade K j)*N 0 (j+1)) := by ring
        _ ≤ _ := by
          rw [cascade]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (hn _ _))
            (by positivity)

theorem half_series : HasSum (fun n : ℕ => (1/2:ℝ)^n) 2 := by
  simpa only [show ((1:ℝ)-1/2)⁻¹ = 2 by norm_num] using hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

end PositiveInterpolation.Window
