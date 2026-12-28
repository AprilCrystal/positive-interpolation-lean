import PositiveInterpolation.Counting
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.BigOperators

/-! A finite grid in place of averaging the singular logarithm.
A monic polynomial of degree N cannot be small at all N+1 grid points. -/
noncomputable section
namespace PositiveInterpolation.Window.Grid
open Real Finset Polynomial

theorem sample (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    ∃ k : ℕ, k ≤ N ∧ |(fwdDiff 1)^[N] f x| ≤ 2^N * |f (x + k)| := by
  induction N generalizing x with
  | zero => exact ⟨0,le_rfl,by simp⟩
  | succ N ih =>
    obtain ⟨i,hi,h₁⟩ := ih x
    obtain ⟨j,hj,h₂⟩ := ih (x+1)
    rw [Function.iterate_succ_apply',fwdDiff,pow_succ]
    have he := abs_sub ((fwdDiff 1)^[N] f (x+1)) ((fwdDiff 1)^[N] f x)
    rcases le_total (2^N * |f (x+1+j)|) (2^N * |f (x+i)|) with h|h
    · exact ⟨i,by omega,by linarith⟩
    · refine ⟨j+1,by omega,?_⟩
      rw [show x + ((j+1:ℕ) : ℝ) = x+1+j by push_cast; ring]
      linarith

theorem monic_sample (P : ℝ[X]) (hp : P.Monic) {N} (hn : P.natDegree = N) :
    ∃ k : ℕ, k ≤ N ∧ (N.factorial : ℝ) ≤ 2^N * |P.eval (k:ℝ)| := by
  subst N
  obtain ⟨k,hk,h⟩ := sample P.eval P.natDegree 0
  rw [P.fwdDiff_iter_degree_eq_factorial,hp.leadingCoeff,one_smul] at h
  exact ⟨k,hk,by simpa using h⟩

def lossRate := log (8 * exp 1)
theorem loss_pos : 0 < lossRate :=
  log_pos (by linarith [one_le_exp (show (0:ℝ) ≤ 1 by norm_num)])

private theorem scale_bound {N : ℕ} (hn : 0 < N) {p : ℝ}
    (h : (N.factorial:ℝ) ≤ 2^N * ((4*(N:ℝ))^N * p)) :
    1 ≤ exp (lossRate * N) * p := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast hn
  have hf : (0:ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hl := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp N hN.le N)
  apply le_of_mul_le_mul_left _ (pow_pos hN N)
  rw [mul_one]
  apply hl.trans
  apply (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq
  rw [mul_comm lossRate,exp_nat_mul,lossRate,exp_log (by positivity),
    show exp (N:ℝ) = exp 1 ^ N by rw [← exp_nat_mul,mul_one]]
  rw [mul_pow,mul_pow,show (8:ℝ) = 2*4 by norm_num,mul_pow]
  ring

/-- On an interval of length 1/4, a sample from the equally spaced grid
gives a product at least (8e)^(-N), allowing arbitrary repetitions. -/
theorem distances (s : Finset ℝ) (m : ℝ → ℕ) (v : ℝ) :
    let N := ∑ x ∈ s, m x
    ∃ y : ℝ, v ≤ y ∧ y ≤ v+1/4 ∧
      1 ≤ exp (lossRate * N) * ∏ x ∈ s, |y-x| ^ m x := by
  intro N
  by_cases he : N = 0
  · have hm : ∀ x ∈ s, m x = 0 := sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)
      |>.mp he
    exact ⟨v,le_rfl,by linarith,by rw [he,prod_eq_one (fun x hx => by rw [hm x hx,pow_zero])]; simp⟩
  have hn := Nat.pos_of_ne_zero he
  let c := 4*(N:ℝ)
  have hc : 0 < c := by unfold c; positivity
  let F := fun x : ℝ => (X - C (c*(x-v))) ^ m x
  have hf (x) (_ : x ∈ s) : (F x).Monic := (monic_X_sub_C _).pow _
  have hd : (∏ x ∈ s, F x).natDegree = N := by
    rw [natDegree_prod_of_monic _ _ hf]
    simp only [F,natDegree_pow,natDegree_X_sub_C,mul_one,N]
  obtain ⟨k,hk,h⟩ := monic_sample _ (monic_prod_of_monic _ _ hf) hd
  let y := v + (k:ℝ)/c
  have h₁ : v ≤ y := le_add_of_nonneg_right (by positivity)
  have h₂ : y ≤ v+1/4 := by
    unfold y; apply add_le_add_left
    rw [div_le_iff₀ hc]
    unfold c
    linarith [show (k:ℝ) ≤ N by exact_mod_cast hk]
  refine ⟨y,h₁,h₂,scale_bound hn ?_⟩
  rw [eval_prod,Finset.abs_prod] at h
  have he (x : ℝ) : |(F x).eval (k:ℝ)| = c^(m x)*|y-x|^m x := by
    rw [show (F x).eval (k:ℝ) = (c*(y-x))^m x by
      simp only [F,eval_pow,eval_sub,eval_X,eval_C]
      congr 1; unfold y; field_simp; ring]
    rw [abs_pow,abs_mul,abs_of_pos hc,mul_pow]
  simp_rw [he] at h
  rw [prod_mul_distrib,prod_pow_eq_pow_sum] at h
  exact h

end PositiveInterpolation.Window.Grid
