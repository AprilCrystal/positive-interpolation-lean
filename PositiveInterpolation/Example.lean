import PositiveInterpolation.Seminorm

/-! A concrete model for the upstream assumptions. Half-integer cuts put
the repeated zero in cluster -1. The strip half-width a/2 is 1/2. -/
noncomputable section
namespace PositiveInterpolation.Window.Example
open Strip Set

def cuts : Levels where
  h n := (n : ℝ) + 1/2
  low n := by linarith
  high n := le_rfl

theorem zero_cluster : cuts.owner 0 = -1 := by norm_num [Levels.owner,cuts]

theorem rim_gap (n : ℤ) (w : ℂ) (hw : w ∈ (cuts.box (show (0:ℝ) < 1 by norm_num) n).rim) :
    1/2 ≤ ‖w‖ := by
  by_contra! h
  have hx := abs_lt.mp ((Complex.abs_re_le_norm w).trans_lt h)
  have hy := abs_lt.mp ((Complex.abs_im_le_norm w).trans_lt h)
  have hu := (Complex.mem_reProdIm.mp hw.1).2
  change (n:ℝ)+1/2 ≤ w.im ∧ w.im ≤ ((n+1:ℤ):ℝ)+1/2 at hu
  push_cast at hu
  have hn : (n:ℝ) < 0 := by linarith [hy.2,hu.1]
  have hn' : (-2:ℝ) < n := by linarith [hy.1,hu.2]
  have h₁ : n < 0 := by exact_mod_cast hn
  have h₂ : -2 < n := by exact_mod_cast hn'
  have he : n = -1 := by omega
  apply hw.2
  refine Complex.mem_reProdIm.mpr ⟨hx,?_⟩
  change (n:ℝ)+1/2 < w.im ∧ w.im < ((n+1:ℤ):ℝ)+1/2
  rw [he]; norm_num; constructor <;> linarith [hy.1,hy.2]

def mult (k : ℕ) (γ : ℝ) := if γ = 0 then k else 0

/-- U(z) = (z/(z+2(b+1)))^k. The bound is independent of the cluster. -/
def model (k : ℕ) (b : ℝ) (hb : 1 < b) :
    StripData (mult k) 1 b ((1+2*(2*(b+1)))^k) 0 := by
  let c := 2*(b+1)
  have hc : 0 < c := by unfold c; linarith
  let F : ℂ → ℂ := fun z => z / (z+c)
  have nz (z : ℂ) (hz : z ∈ band (b+1)) : z+(c:ℂ) ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp only [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at he
    unfold c at he
    linarith [(abs_lt.mp (show |z.re| < b+1 from hz)).1]
  have hd : DifferentiableOn ℂ F (band (b+1)) :=
    differentiableOn_id.div (differentiableOn_id.add (differentiableOn_const (c:ℂ))) nz
  refine ⟨cuts,F^k,by norm_num,hb,by change 0 ≤ (1+2*c)^k; positivity,hd.pow k,?_,?_,?_⟩
  · intro z hz
    rw [Pi.pow_apply,norm_pow]
    apply pow_le_one₀ (norm_nonneg _)
    unfold F
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (nz z hz)),one_mul]
    have he : ‖z‖^2 ≤ ‖z+(c:ℂ)‖^2 := by
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
        Complex.ofReal_re,Complex.ofReal_im,add_zero]
      have hh : 0 ≤ 2*z.re+c := by unfold c; linarith [(abs_lt.mp (show |z.re| < b+1 from hz)).1]
      nlinarith [mul_nonneg hc.le hh]
    nlinarith [norm_nonneg (z+(c:ℂ))]
  · intro γ hγ
    by_cases h : γ = 0
    · subst γ
      have ha := hd.analyticAt ((band_open _).mem_nhds (show node 0 ∈ band (b+1) by
        change |(node 0).re| < _; rw [node_re,abs_zero]; linarith))
      have h1 : 1 ≤ analyticOrderAt F (node 0) :=
        ENat.one_le_iff_ne_zero.mpr (analyticOrderAt_ne_zero.mpr ⟨ha,by simp [F,node]⟩)
      rw [analyticOrderAt_pow ha,nsmul_eq_mul]
      simpa [mult] using mul_le_mul_of_nonneg_left h1 (show (0 : ℕ∞) ≤ k from bot_le)
    · simp [mult,h] at hγ
  · intro n w hw
    have hw' := rim_gap n w hw
    have hwB := cuts.within (show (0:ℝ) < 1 by norm_num) n hw.1
    have hn : w+(c:ℂ) ≠ 0 := nz w (show |w.re| < b+1 by
      change |w.re| < 1 at hwB; linarith)
    have h1 : 1 ≤ (1+2*c)*‖F w‖ := by
      unfold F
      rw [norm_div,← mul_div_assoc,le_div_iff₀ (norm_pos_iff.mpr hn),one_mul]
      apply (norm_add_le _ _).trans
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]; nlinarith
    rw [pow_zero,mul_one,Pi.pow_apply,norm_pow,← mul_pow]
    exact one_le_pow₀ h1

end PositiveInterpolation.Window.Example
