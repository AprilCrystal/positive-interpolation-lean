import PositiveInterpolation.Iteration
import PositiveInterpolation.SmoothSum

noncomputable section
namespace PositiveInterpolation.Window
open Real Strip

/-- Telescoping the successive remainders includes the correction at
zero. The correction series converges as a consequence of the identity. -/
theorem sum_corrections {p g e : ℕ → ℂ} {P : ℂ}
    (hp : HasSum p P) (hg : Summable g)
    (he : ∀ n, p n + g (n+1) = g n + e n) : HasSum e (P - g 0) := by
  have hs := (summable_nat_add_iff 1).mpr hg
  have h := (hp.add hs.hasSum).sub hg.hasSum
  rw [hg.tsum_eq_zero_add] at h
  convert h using 1
  · funext n; rw [he]; abel
  · abel

namespace Chain
variable {J : Type*} {a B W : ℝ} {K : ℕ → ℝ} {k : ℕ} {E : Set ℝ} {m : ℝ → ℕ}
  {f : J → ℝ → ℝ} (u : Chain m E a B W K k f)

theorem remainder (j n : ℕ) :
    seminorm a (u.g n) j ≤ (1/2:ℝ)^n * (cascade K j * seminorm a f j) := by
  have h := triangular (N := fun n => seminorm a (u.g n)) u.coeff
    (fun n => (u.inputs n).nonneg) (u.inputs 0).mono u.drop j n
  rwa [u.initial] at h

theorem input_sum (j : ℕ) : Summable fun n => seminorm a (u.g n) j :=
  (half_series.summable.mul_right _).of_nonneg_of_le
    (fun n => (u.inputs n).nonneg j) (u.remainder j)

theorem output_sum (j : ℕ) : Summable fun n => seminorm B (u.p n) j :=
  ((u.input_sum (j+k)).mul_left _).of_nonneg_of_le
    (fun n => (u.outputs n).nonneg j) (fun n => u.keep n j)

theorem limit : Decays B (series u.p) := (decays_series u.outputs u.output_sum).1

theorem estimate (j : ℕ) :
    seminorm B (series u.p) j ≤
    2 * K j * cascade K (j+k) * W * seminorm a f (j+k) := by
  have h₁ := (u.output_sum j).tsum_le_tsum (fun n => u.keep n j)
    ((u.input_sum (j+k)).mul_left (K j*W))
  rw [tsum_mul_left] at h₁
  have h₂ := (u.input_sum (j+k)).tsum_le_tsum (u.remainder (j+k))
    (half_series.summable.mul_right _)
  rw [tsum_mul_right,half_series.tsum_eq] at h₂
  apply ((decays_series u.outputs u.output_sum).2 j).trans
  apply (h₁.trans (mul_le_mul_of_nonneg_left h₂ (mul_nonneg (u.coeff j) u.scale))).trans_eq
  ring

theorem data (t : J) (γ : ℝ) (j : ℕ) (hj : j < m γ) :
    jet j (node γ) (asC (series u.p t)) - jet j (node γ) (asC (f t)) =
    if γ = 0 then (↑(∑' n, u.c n j) : ℂ) else 0 := by
  have hp := series_jets u.outputs (u.output_sum 0) t γ j
  have hg := (series_jets u.inputs (u.input_sum 0) t γ j).summable
  have he := (sum_corrections (e := fun n => if γ = 0 then (u.c n j:ℂ) else 0)
    hp hg (fun n => u.jets n t γ j hj)).tsum_eq.symm
  rw [u.initial] at he
  by_cases h : γ = 0 <;> simpa [h,Complex.ofReal_tsum] using he

end Chain

/-- All dependence on the distance to zero is displayed outside this constant. -/
def constant64 (a B C D : ℝ) (j : ℕ) :=
  let K := oneCost a B C D
  2 * K j * cascade K (j + loss64 a B C D) * exp ((a+B)*C*buffer K)

theorem constant64_nonneg (a B C D : ℝ) (j : ℕ) : 0 ≤ constant64 a B C D j :=
  mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (cost_nonneg _ _ _ _ _))
    (zero_le_one.trans (cascade_one (cost_nonneg a B C D) _))) (exp_pos _).le

variable {J : Type*} {a B C D δ : ℝ} {E : Set ℝ} {m : ℝ → ℕ} {f : J → ℝ → ℝ}

/-- The centered theorem in moment form. -/
theorem centered (d : Nodes m D δ) (ha : 0 < a) (hb : a < B) (hc : 1 ≤ C)
    (he : IsClosed E) (hr : room E C) (hf : Decays a f) :
    ∃ (p : J → ℝ → ℝ) (c : ℕ → ℝ), Decays B p ∧
      (∀ t x, 0 ≤ p t x) ∧ (∀ t, tsupport (p t) ⊆ E) ∧
      (∀ t γ j, j < m γ →
        jet j (node γ) (asC (p t)) - jet j (node γ) (asC (f t)) =
          if γ = 0 then (c j:ℂ) else 0) ∧
      (∀ j, seminorm B p j ≤ constant64 a B C D j * exp (growth a B C D / δ) *
        seminorm a f (j+loss64 a B C D)) := by
  let u := iterate d ha hb hc he hr hf
  refine ⟨series u.p,fun j => ∑' n, u.c n j,u.limit,
    fun t x => tsum_nonneg (fun n => u.positive n t x),
    series_support he u.supported,u.data,fun j => ?_⟩
  apply (u.estimate j).trans_eq
  unfold constant64 scale64
  ring

end PositiveInterpolation.Window
