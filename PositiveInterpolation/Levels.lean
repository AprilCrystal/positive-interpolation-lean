import PositiveInterpolation.CauchyBox
import PositiveInterpolation.Contours
import Mathlib.Analysis.Complex.Liouville

noncomputable section
namespace PositiveInterpolation.Window
open Strip Set Metric

/-- The horizontal levels from Lemma 6.8. -/
structure Levels where
  h : ℤ → ℝ
  low : ∀ n : ℤ, (n : ℝ) ≤ h n
  high : ∀ n, h n ≤ (n : ℝ) + 1/2

namespace Levels
variable (s : Levels) {a : ℝ} (ha : 0 < a)

theorem mono : StrictMono s.h := by
  intro i j hij
  have h : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
  linarith [s.high i,s.low j]

def box (s : Levels) {a : ℝ} (ha : 0 < a) (n : ℤ) : Box where
  d := a/2
  lo := s.h n
  hi := s.h (n+1)
  pos := half_pos ha
  lower := by
    have h := s.low (n+1)
    push_cast at h
    linarith [s.high n]
  upper := by
    have h := s.high (n+1)
    push_cast at h
    linarith [s.low n]

def owner (γ : ℝ) : ℤ := if s.h ⌊γ⌋ ≤ γ then ⌊γ⌋ else ⌊γ⌋-1

theorem bracket (γ : ℝ) : s.h (s.owner γ) ≤ γ ∧ γ ≤ s.h (s.owner γ + 1) := by
  have hl := Int.floor_le γ
  have hh := Int.lt_floor_add_one γ
  unfold owner
  split
  · have h := s.low (⌊γ⌋+1)
    push_cast at h
    constructor <;> linarith
  · rw [sub_add_cancel]
    have h := s.high (⌊γ⌋-1)
    push_cast at h
    constructor <;> linarith

include ha
theorem loc (n) (w) (hw : w ∈ (s.box ha n).body) :
    |w.re| ≤ a/2 ∧ |w.im - n| ≤ 2 := by
  obtain ⟨hx,hy⟩ := Complex.mem_reProdIm.mp hw
  change s.h n ≤ w.im ∧ w.im ≤ s.h (n+1) at hy
  have h := s.high (n+1)
  push_cast at h
  exact ⟨abs_le.mpr hx,abs_le.mpr (by constructor <;> linarith [s.low n,hy.1,hy.2])⟩

theorem within (n) : (s.box ha n).body ⊆ band a :=
  fun w hw => lt_of_le_of_lt (s.loc ha n w hw).1 (by linarith)

theorem contains (γ) : node γ ∈ (s.box ha (s.owner γ)).body := by
  apply Complex.mem_reProdIm.mpr
  change (node γ).re ∈ Icc (-(a/2)) (a/2) ∧
    (node γ).im ∈ Icc (s.h (s.owner γ)) (s.h (s.owner γ + 1))
  rw [node_re,show (node γ).im = γ by simp [node]]
  exact ⟨⟨by linarith,by linarith⟩,s.bracket γ⟩

theorem excludes {γ : ℝ} (hz : node γ ∈ (s.box ha (s.owner γ)).core)
    (n : ℤ) (hne : n ≠ s.owner γ) : node γ ∉ (s.box ha n).body := by
  intro hn
  have h1 := (Complex.mem_reProdIm.mp hz).2
  have h2 := (Complex.mem_reProdIm.mp hn).2
  change s.h (s.owner γ) < _ ∧ _ < s.h (s.owner γ+1) at h1
  change s.h n ≤ _ ∧ _ ≤ s.h (n+1) at h2
  rcases lt_or_gt_of_ne hne with h|h
  · exact (not_lt_of_ge (s.mono.monotone (show n+1 ≤ s.owner γ by omega))) (h1.1.trans_le h2.2)
  · exact (not_lt_of_ge (s.mono.monotone (show s.owner γ+1 ≤ n by omega))) (h2.1.trans_lt h1.2)
end Levels

/-- The upstream inputs (6.5) and Lemma 6.8. The product form of the
lower bound excludes zeros even with Lean's convention that 0⁻¹ = 0. -/
structure StripData (m : ℝ → ℕ) (a b R : ℝ) (M : ℕ) where
  levels : Levels
  U : ℂ → ℂ
  pos : 0 < a
  wide : a < b
  nonneg : 0 ≤ R
  hol : DifferentiableOn ℂ U (band (b+1))
  bounded : ∀ z ∈ band (b+1), ‖U z‖ ≤ 1
  order : ∀ γ, 0 < m γ → (m γ : ℕ∞) ≤ analyticOrderAt U (node γ)
  lower : ∀ n w, w ∈ (levels.box pos n).rim → 1 ≤ R * r n ^ M * ‖U w‖

namespace StripData
variable {m : ℝ → ℕ} {a b R : ℝ} {M : ℕ} (s : StripData m a b R M)

theorem derivative (z) (hz : z ∈ band (b+1/2)) : ‖deriv s.U z‖ ≤ 2 := by
  have sub : closedBall z (1/2) ⊆ band (b+1) := by
    intro w hw
    have h := Complex.abs_re_le_norm (w-z)
    rw [Complex.sub_re] at h
    rw [mem_closedBall,dist_eq_norm] at hw
    change |z.re| < _ at hz
    change |w.re| < _
    linarith [abs_sub_abs_le_abs_sub w.re z.re]
  have h := s.hol.mono sub
  have hd : DiffContOnCl ℂ s.U (ball z (1/2)) :=
    ⟨h.mono ball_subset_closedBall, h.continuousOn.mono closure_ball_subset_closedBall⟩
  simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1/2)
    hd (fun w hw => s.bounded w (sub (sphere_subset_closedBall hw)))

theorem avoids (n w) (hw : w ∈ (s.levels.box s.pos n).rim) : s.U w ≠ 0 := by
  intro e
  have h := s.lower n w hw
  norm_num [e] at h

theorem owns (γ) (hγ : 0 < m γ) :
    node γ ∈ (s.levels.box s.pos (s.levels.owner γ)).core := by
  have hz : s.U (node γ) = 0 := apply_eq_zero_of_analyticOrderAt_ne_zero
    (ne_of_gt ((ENat.coe_lt_coe.mpr hγ).trans_le (s.order γ hγ)))
  by_contra h
  exact s.avoids _ _ ⟨s.levels.contains s.pos γ,h⟩ hz

def contours : Contours m a b (Box.cost (a/2)) 2 R M where
  S n := (s.levels.box s.pos n).rim
  L n := (s.levels.box s.pos n).normalized
  U := s.U
  bounds n := by
    refine ⟨s.pos,s.wide,(s.levels.box s.pos n).compact.isClosed,?_,?_,s.derivative,
      s.avoids n,?_,by simp,by norm_num [s.nonneg]⟩
    · intro w hw
      have h := s.levels.loc s.pos n w hw.1
      exact ⟨h.1.trans (by linarith [s.pos]),h.2⟩
    · apply s.hol.mono
      intro z hz; change |z.re| < _ at *; linarith
    · intro w hw
      rw [norm_inv,← one_div,div_le_iff₀ (norm_pos_iff.mpr (s.avoids n w hw))]
      exact s.lower n w hw
  narrow n w hw := (s.levels.loc s.pos n w hw.1).1
  order := s.order
  owner := s.levels.owner
  inside γ hγ _ hf := Box.inside_near _ (hf.mono (s.levels.within s.pos _)) (s.owns γ hγ)
  outside γ hγ n hn _ hf := Box.outside_near _ (hf.mono (s.levels.within s.pos n))
    (s.levels.excludes s.pos (s.owns γ hγ) n hn)

end StripData
end PositiveInterpolation.Window
