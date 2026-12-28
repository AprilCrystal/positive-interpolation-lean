import PositiveInterpolation.JetOrder

noncomputable section
namespace PositiveInterpolation.Strip
open MeasureTheory Real Topology Filter
open scoped ComplexConjugate

def kernelJ (j : ℕ) (z : ℂ) (x : ℝ) := Complex.exp (z*x) * (x:ℂ)^j
def realPart (v : ℝ → ℂ) (x : ℝ) : ℂ := (v x).re
def asC (f : ℝ → ℝ) (x : ℝ) : ℂ := f x

variable {f g : ℝ → ℂ} {a C b D : ℝ} {z : ℂ} {j : ℕ}

theorem integrand (f : ℝ → ℂ) (j : ℕ) (z : ℂ) :
    coeff (mulX^[j] f) z = fun x => kernelJ j z x * f x := by
  have he (x : ℝ) : (mulX^[j] f) x = (x : ℂ)^j * f x := by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', mulX, ih]; ring
  funext x
  rw [coeff, he, kernelJ, mul_assoc]

theorem jet_def (f : ℝ → ℂ) (z : ℂ) (j : ℕ) :
    jet j z f = ∫ x, kernelJ j z x * f x :=
  congrArg (fun h : ℝ → ℂ => ∫ x, h x) (integrand f j z)

theorem Fast.jet_int (h : Fast f a C) (hz : z.re = 0) (j : ℕ) :
    Integrable (fun x => kernelJ j z x * f x) := by
  obtain ⟨d,c,hd,_,ht⟩ := factors h.rate j
  rw [← integrand]
  exact (ht f C h).int (by simpa [hz] using hd)

theorem jet_add (h : Fast f a C) (hg : Fast g b D) (hz : z.re = 0) (j : ℕ) :
    jet j z (f+g) = jet j z f + jet j z g := by
  simp only [jet_def, Pi.add_apply, mul_add]
  exact integral_add (h.jet_int hz j) (hg.jet_int hz j)

theorem jet_scalar (f : ℝ → ℂ) (z : ℂ) (j : ℕ) (c : ℂ) :
    jet j z (fun x => c*f x) = c * jet j z f := by
  rw [jet_def, jet_def, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => mul_left_comm _ _ _)

theorem jet_real (h : Fast f a C) (hz : z.re = 0) (j : ℕ) :
    jet j z (realPart f) = (jet j z f + conj (jet j (conj z) f))/2 := by
  have h1 := h.jet_int hz j
  have h2 := h.jet_int (z := conj z) (by simpa using hz) j
  have h3 : Integrable (fun x => conj (kernelJ j (conj z) x * f x)) := Complex.conjCLE.toContinuousLinearMap.integrable_comp h2
  rw [jet_def, jet_def, jet_def, ← integral_conj, ← integral_add h1 h3, ← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  have hr : (realPart f x) = (f x + conj (f x))/2 := by
    apply Complex.ext <;> simp [realPart]
  rw [hr]
  simp only [kernelJ, map_mul, map_pow, Complex.conj_ofReal, ← Complex.exp_conj, starRingEnd_self_apply]
  ring

theorem jet_hasSum {ι : Type*} [Countable ι] {v : ι → ℝ → ℂ} {W : ι → ℝ} (ha : 0 < a)
    (hv : ∀ n, Fast (v n) a (W n)) (hw : Summable W) (hz : z.re = 0) (j : ℕ) :
    HasSum (fun n => jet j z (v n)) (jet j z (fun x => ∑' n, v n x)) := by
  obtain ⟨d,c,hd,hc,h⟩ := factors ha j
  have hi (n : ι) := (hv n).jet_int hz j
  have hs : Summable (fun n => ∫ x, ‖kernelJ j z x * v n x‖) := by
    apply ((hw.mul_right c).mul_right (∫ x : ℝ, exp (-(d*|x|)))).of_nonneg_of_le
    · exact fun _ => integral_nonneg fun _ => norm_nonneg _
    intro n
    rw [← integral_const_mul]
    apply integral_mono (hi n).norm ((decay_int hd).const_mul _)
    intro x
    have t := (h (v n) _ (hv n)).est z x
    rw [integrand] at t
    simpa [hz] using t
  simpa only [jet_def,tsum_mul_left] using hasSum_integral_of_summable_integral_norm hi hs

theorem jet_sum {v : ℤ → ℝ → ℂ} {W : ℤ → ℝ} (ha : 0 < a)
    (hv : ∀ n, Fast (v n) a (W n)) (hw : Summable W) (hz : z.re = 0) (j : ℕ) :
    jet j z (fun x => ∑' n, v n x) = ∑' n, jet j z (v n) :=
  (jet_hasSum ha hv hw hz j).tsum_eq.symm

theorem cluster_sum {v : ℤ → ℝ → ℂ} {W : ℤ → ℝ} (ha : 0 < a)
    (hv : ∀ n, Fast (v n) a (W n)) (hw : Summable W) (hz : z.re = 0)
    (hf : Fast f b C) (i : ℤ)
    (hin : (↑(j+1 : ℕ) : ℕ∞) ≤ analyticOrderAt (transform (v i) - transform f) z)
    (hout : ∀ n, n ≠ i → (↑(j+1 : ℕ) : ℕ∞) ≤ analyticOrderAt (transform (v n)) z) :
    jet j z (fun x => ∑' n, v n x) = jet j z f := by
  rw [jet_sum ha hv hw hz, tsum_eq_single i (fun n hn => jet_of_order (hv n) hz (hout n hn))]
  exact jet_eq_of_order (hv i) hf hz hin

end PositiveInterpolation.Strip
