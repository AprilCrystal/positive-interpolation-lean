import PositiveInterpolation.Kernel
import Mathlib.Topology.Order.MonotoneConvergence

noncomputable section
namespace PositiveInterpolation
open Real Filter Set Topology

def stage (b : ℝ) (h : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => seed b
  | n+1 => step b (h 0) (stage b (fun k => h (k+1)) n)

def budget (b : ℝ) (h : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, cost (b * h i)

theorem increasing (b : ℝ) (h : ℕ → ℝ) (x : ℝ) :
    Monotone (fun n => stage b h n x) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing h x with
  | zero => exact (seed_bounds b (h 0) x).1
  | succ n ih => exact step_mono b (h 0) (fun y => ih (fun k => h (k+1)) y) x

theorem upper (b : ℝ) (h : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    stage b h n x ≤ exp (budget b h n) * seed b x := by
  induction n generalizing h x with
  | zero => simp [stage, budget]
  | succ n ih =>
    let t := fun k => h (k+1)
    have he : budget b h (n+1) = budget b t n + cost (b*h 0) := by
      unfold budget
      rw [Finset.sum_range_succ']
    rw [he, exp_add, mul_assoc]
    calc
      _ ≤ step b (h 0) (fun y => exp (budget b t n) * seed b y) x :=
        step_mono b (h 0) (fun y => ih t y) x
      _ = exp (budget b t n) * step b (h 0) (seed b) x := by unfold step; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((seed_bounds b (h 0) x).2.trans
        (mul_le_mul_of_nonneg_right (step_cost _) (by unfold seed; exact one_div_nonneg.mpr (cosh_pos _).le))) (exp_pos _).le

def envelope (b : ℝ) (h : ℕ → ℝ) (x : ℝ) := ⨆ n, stage b h n x

variable {b B : ℝ} {h : ℕ → ℝ}

theorem converges (hc : ∀ n, budget b h n ≤ B) (x : ℝ) :
    Tendsto (fun n => stage b h n x) atTop (𝓝 (envelope b h x)) := by
  apply tendsto_atTop_ciSup (increasing b h x)
  refine ⟨exp B * seed b x, forall_mem_range.mpr fun n => ?_⟩
  exact (upper b h n x).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hc n))
    (one_div_nonneg.mpr (cosh_pos _).le))

theorem envelope_bounds (hb : 0 ≤ b) (hc : ∀ n, budget b h n ≤ B) (x : ℝ) :
    exp (-(b*|x|)) ≤ envelope b h x ∧
    envelope b h x ≤ 2 * exp B * exp (-(b*|x|)) := by
  constructor
  · apply ge_of_tendsto (converges hc x)
    exact Eventually.of_forall fun n => (seed_decay hb x).1.trans
      (increasing b h x (Nat.zero_le n))
  · apply le_of_tendsto_of_tendsto' (converges hc x) tendsto_const_nhds
    intro n
    refine (upper b h n x).trans ?_
    rw [mul_comm 2, mul_assoc]
    exact mul_le_mul (exp_le_exp.mpr (hc n)) (seed_decay hb x).2
      (one_div_nonneg.mpr (cosh_pos _).le) (exp_pos _).le

theorem tail_budget (hc : ∀ n, budget b h n ≤ B) (n : ℕ) :
    budget b (fun k => h (k+1)) n ≤ B := by
  specialize hc (n+1)
  unfold budget at *
  rw [Finset.sum_range_succ'] at hc
  exact (le_add_of_nonneg_right (show 0 ≤ cost (b*h 0) by
    unfold cost; exact le_min (by positivity) (sq_nonneg _))).trans hc

theorem envelope_step (hc : ∀ n, budget b h n ≤ B) :
    envelope b h = step b (h 0) (envelope b (fun k => h (k+1))) := by
  funext x
  apply tendsto_nhds_unique ((converges hc x).comp (tendsto_add_atTop_nat 1))
  exact (tendsto_const_nhds.mul ((converges (tail_budget hc) (x+h 0)).add
    (converges (tail_budget hc) (x-h 0)))).div_const 2

end PositiveInterpolation
