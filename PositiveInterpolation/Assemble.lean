import PositiveInterpolation.Corrections

noncomputable section
namespace PositiveInterpolation.Window
open Real Strip Filter Topology
open scoped ComplexConjugate

variable {a B C A H : ℝ} {M : ℕ} {v : ℤ → ℝ → ℂ} {u mass : ℤ → ℝ}
  {N D F : ℕ → ℝ} {Q f : ℝ → ℝ} {z : ℂ} {j : ℕ}

theorem sum_fast {g : ℤ → ℝ → ℂ} {W : ℤ → ℝ} (hb : 0 < B)
    (h : ∀ n, Fast (g n) B (W n)) (hs : Summable W) :
    Fast (combination g) B (∑' n, W n) := by
  have hu (n : ℤ) (x : ℝ) : ‖g n x‖ ≤ W n :=
    ((h n).bound x).trans (mul_le_of_le_one_right (h n).pos
      (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  refine ⟨hb, tsum_nonneg fun n => (h n).pos,
    continuous_tsum (fun n => (h n).cont) hs hu, fun x => ?_⟩
  have hn := hs.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => hu n x)
  unfold combination
  rw [← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm hn).trans
    (hn.tsum_le_tsum (fun n => (h n).bound x) (hs.mul_right _))

theorem fast_sum {g : ℤ → ℝ → ℂ} {W : ℤ → ℝ}
    (h : ∀ n, Fast (g n) B (W n)) (hs : Summable W) (x : ℝ) :
    Summable fun n => g n x :=
  Summable.of_norm_bounded (hs.mul_right (exp (-(B*|x|)))) fun n => (h n).bound x

theorem fast_re {g : ℝ → ℂ} (h : Fast g a C) : Fast (Strip.realPart g) a C := by
  refine ⟨h.rate,h.pos,Complex.continuous_ofReal.comp (Complex.continuous_re.comp h.cont), fun x => ?_⟩
  rw [Strip.realPart, Complex.norm_real, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (h.bound _)

def correction (u mass : ℤ → ℝ) (Q : ℝ → ℝ) :=
  combination (fun n => asC (extra u mass Q n))

variable (h : Batches v u mass a B C A M N D) (q : Major Q (rate a B C) H F)
include h q

theorem Batches.decompose :
    asC (total (positive v u mass Q)) = Strip.realPart (combination v) + correction u mass Q := by
  funext x
  have hs := charge_sum a B C A M N
  have hv := fast_sum h.fast hs x
  have he := fast_sum (h.extra_fast q) (hs.mul_left (F 0 * exp H)) x
  have hm : Summable (fun n => extra u mass Q n x) := by
    exact Complex.summable_ofReal.mp he
  have hvre : Summable (fun n => (v n x).re) := Summable.of_norm_bounded hv.norm
    (fun _ => Complex.abs_re_le_norm _)
  change (↑(∑' n, ((v n x).re + extra u mass Q n x)) : ℂ) =
    ↑(∑' n, v n x).re + ∑' n, (extra u mass Q n x : ℂ)
  rw [hvre.tsum_add hm, Complex.ofReal_add, Complex.re_tsum hv, Complex.ofReal_tsum, Complex.ofReal_tsum]

theorem Batches.jet_match (hf : Fast (asC f) a (N 0)) (hz : z.re = 0)
    (hv : jet j z (combination v) = jet j z (asC f))
    (hv' : jet j (conj z) (combination v) = jet j (conj z) (asC f)) :
    jet j z (asC (total (positive v u mass Q))) =
      jet j z (asC f) + jet j z (correction u mass Q) := by
  have hb := h.ha.trans h.hB
  have hs := charge_sum a B C A M N
  have h1 := sum_fast hb h.fast hs
  have h2 := sum_fast hb (h.extra_fast q) (hs.mul_left (F 0 * exp H))
  rw [h.decompose q, correction, jet_add (fast_re h1) h2 hz, jet_real h1 hz, hv, hv',
    ← jet_real hf hz]
  rfl

theorem Batches.correction_zero (hz : z.re = 0)
    (ho : (↑(j+1 : ℕ) : ℕ∞) ≤ analyticOrderAt (transform (asC Q)) z) :
    jet j z (correction u mass Q) = 0 := by
  have hb := h.ha.trans h.hB
  have hs := (charge_sum a B C A M N).mul_left (F 0 * exp H)
  unfold correction combination
  rw [jet_sum hb (h.extra_fast q) hs hz]
  refine (tsum_congr (g := fun _ : ℤ => (0:ℂ)) ?_).trans (by simp)
  intro n
  have he : asC (extra u mass Q n) =
      fun x => (mass n : ℂ) * asC Q (x-u n) := by ext; simp [asC,extra]
  rw [he, jet_scalar, jet_shift_zero (major_fast (hb.trans_le h.b_rate) q) hz ho, mul_zero]

end PositiveInterpolation.Window
