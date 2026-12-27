import PositiveInterpolation.Cutoff

noncomputable section
namespace PositiveInterpolation.Window
open Real Filter Topology
open scoped ContDiff

variable {g : ℤ → ℝ → ℝ} {b : ℝ} {W : ℕ → ℝ}

/-- A single summable envelope suffices for all derivatives. -/
structure Controlled (g : ℤ → ℝ → ℝ) (b : ℝ) (W : ℕ → ℝ) : Prop where
  pos : 0 ≤ b
  smooth : ∀ n, ContDiff ℝ ∞ (g n)
  bounds : ∀ j n x, exp (b*|x|) * ‖iteratedDeriv j (g n) x‖ ≤ W j * decay n

def total (g : ℤ → ℝ → ℝ) (x : ℝ) := ∑' n, g n x

theorem Controlled.plain (h : Controlled g b W) (j : ℕ) (n : ℤ) (x : ℝ) :
    ‖iteratedFDeriv ℝ j (g n) x‖ ≤ W j * decay n := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hb := h.pos
  exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_exp (by positivity :
    0 ≤ b*|x|))).trans (h.bounds j n x)

theorem Controlled.sum (h : Controlled g b W) (x : ℝ) : Summable fun n => g n x := by
  apply Summable.of_norm_bounded (decay_sum.mul_left (W 0))
  intro n
  simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using h.plain 0 n x

theorem Controlled.regular (h : Controlled g b W) : ContDiff ℝ ∞ (total g) :=
  contDiff_tsum (N := ⊤) h.smooth (fun j _ => decay_sum.mul_left (W j))
    (fun j n x _ => h.plain j n x)

theorem Controlled.bound (h : Controlled g b W) (j : ℕ) (x : ℝ) :
    exp (b*|x|) * ‖iteratedDeriv j (total g) x‖ ≤ W j * ∑' n, decay n := by
  have hs := decay_sum.mul_left (W j)
  have hn : Summable (fun n => ‖iteratedFDeriv ℝ j (g n) x‖) :=
    hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => h.plain j n x)
  unfold total
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedFDeriv_tsum_apply
    (N := ⊤) h.smooth (fun k _ => decay_sum.mul_left (W k))
    (fun k n y _ => h.plain k n y) le_top x]
  apply (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hn) (exp_pos _).le).trans
  rw [← tsum_mul_left, ← tsum_mul_left]
  apply (hn.mul_left _).tsum_le_tsum _ hs
  intro n
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using h.bounds j n x

end PositiveInterpolation.Window
