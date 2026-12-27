import PositiveInterpolation.Majorant
import PositiveInterpolation.Step
import PositiveInterpolation.JetSum

noncomputable section
namespace PositiveInterpolation.Window
open Real Strip Topology
open scoped ContDiff

def positive (v : ℤ → ℝ → ℂ) (u mass : ℤ → ℝ) (Q : ℝ → ℝ) (n : ℤ) (x : ℝ) :=
  (v n x).re + mass n * Q (x-u n)

/-- mass is the right side of (6.7) at the center, before the derivative
constant. D 0 is normalized to one by increasing the mass if necessary. -/
structure Batches (v : ℤ → ℝ → ℂ) (u mass : ℤ → ℝ)
    (a B C A : ℝ) (M : ℕ) (N D : ℕ → ℝ) : Prop where
  ha : 0 < a
  hB : a < B
  hC : 1 ≤ C
  hA : 1 ≤ A
  hN : ∀ l, 0 ≤ N l
  hD : ∀ j, 0 ≤ D j
  norm : D 0 = 1
  center : ∀ n, |u n| ≤ C * width M A n
  pos : ∀ n, 0 ≤ mass n
  size : ∀ l n, mass n ≤ exp (a*|u n|) * r n ^ M * (N l / r n ^ l)
  reg : ∀ n, ContDiff ℝ ∞ (v n)
  estimate : ∀ j n x, ‖iteratedDeriv j (v n) x‖ ≤
    D j * r n ^ j * (mass n * exp (-(rate a B C * |x-u n|)))

structure Major (Q : ℝ → ℝ) (b H : ℝ) (F : ℕ → ℝ) : Prop where
  reg : ContDiff ℝ ∞ Q
  pos : 0 ≤ H
  constants : ∀ j, 0 ≤ F j
  lo : ∀ x, exp (-(b*|x|)) ≤ Q x
  hi : ∀ j x, exp (b*|x|) * ‖iteratedDeriv j Q x‖ ≤ F j * exp H

variable {a B C A H : ℝ} {M : ℕ} {v : ℤ → ℝ → ℂ} {u mass : ℤ → ℝ}
  {N D F : ℕ → ℝ} {Q : ℝ → ℝ}

theorem from_majorant {m : ℝ → ℕ} {δ d b : ℝ} (hb : 0 < b) (hn : Nodes m d δ) :
    ∃ Q, Major Q b (low b d / δ) (prefactor b d) ∧ ∀ γ : ℝ, γ ≠ 0 →
      (m γ : ℕ∞) ≤ analyticOrderAt (transform (asC Q)) (γ * Complex.I) := by
  obtain ⟨q,hq,hl,hu,_,hz⟩ := positive_majorant hb hn
  have hd := hn.density
  have he := hn.gap
  refine ⟨q, ⟨hq, ?_, ?_, hl, ?_⟩, hz⟩
  · have h2 := log_pos (by norm_num : (1:ℝ) < 2)
    unfold low; positivity
  · intro j
    unfold prefactor
    exact mul_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by positivity)
  · intro j x
    simpa only [Real.norm_eq_abs] using hu j j le_rfl x

theorem re_deriv {g : ℝ → ℂ} (h : ContDiff ℝ ∞ g) (j : ℕ) :
    iteratedDeriv j (fun x => (g x).re) = fun x => (iteratedDeriv j g x).re := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, ih]
    funext x
    have hd := h.differentiable_iteratedDeriv j (by exact_mod_cast
      (WithTop.coe_lt_top j : (j:ℕ∞) < ⊤)) x
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt).deriv

variable (h : Batches v u mass a B C A M N D) (q : Major Q (rate a B C) H F)
include h q

theorem Batches.prepare :
    Prepared (positive v u mass Q) u a B C A H M N (fun j => D j + F j) := by
  refine ⟨h.ha,h.hB,h.hC,h.hA,h.hN,fun j => add_nonneg (h.hD j) (q.constants j),
    h.center, ?_, ?_, ?_⟩
  · intro n x
    have hv := h.estimate 0 n x
    rw [h.norm, iteratedDeriv_zero, pow_zero, one_mul, one_mul] at hv
    unfold positive
    linarith [Complex.abs_re_le_norm (v n x), neg_le_abs (v n x).re,
      mul_le_mul_of_nonneg_left (q.lo (x-u n)) (h.pos n)]
  · intro n
    exact (Complex.reCLM.contDiff.comp (h.reg n)).add
      (contDiff_const.mul (q.reg.comp (contDiff_id.sub contDiff_const)))
  · intro j l n x
    have hj : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤)
    have hg : ContDiff ℝ ∞ (fun x => Q (x-u n)) := q.reg.comp (contDiff_id.sub contDiff_const)
    have hv : ContDiff ℝ ∞ (fun x => (v n x).re) := Complex.reCLM.contDiff.comp (h.reg n)
    change ‖iteratedDeriv j ((fun x => (v n x).re) + (fun x => mass n * Q (x-u n))) x‖ ≤ _
    rw [iteratedDeriv_add (hv.of_le hj).contDiffAt
      ((contDiff_const.mul hg).of_le hj).contDiffAt, re_deriv (h.reg n),
      iteratedDeriv_const_mul (hg.of_le hj).contDiffAt]
    simp only [sub_eq_add_neg, iteratedDeriv_comp_add_const]
    apply (norm_add_le _ _).trans
    let Z := exp (-(rate a B C * |x-u n|))
    have hz : 0 ≤ Z := (exp_pos _).le
    have hm := h.pos n
    have hr := rp n
    have hq := q.hi j (x-u n)
    have qle : ‖iteratedDeriv j Q (x-u n)‖ ≤ F j * exp H * Z := by
      unfold Z; rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_comm]
      exact hq
    have hm' : exp H * (mass n * Z) ≤ sizeAt a B C H M N l n (u n) x := by
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h.size l n) hz)
        (exp_pos H).le).trans_eq
      unfold sizeAt Z
      rw [exp_sub, exp_neg]; ring
    rw [add_mul, add_mul]
    apply add_le_add
    · rw [Real.norm_eq_abs]
      exact ((Complex.abs_re_le_norm _).trans (h.estimate j n x)).trans
        (mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left (mul_nonneg hm hz)
          (one_le_exp q.pos)).trans hm') (mul_nonneg (h.hD j) (by positivity)))
    · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hm]
      have hf := q.constants j
      calc
        _ ≤ mass n * (F j * exp H * Z) := mul_le_mul_of_nonneg_left qle hm
        _ = F j * (exp H * (mass n * Z)) := by ring
        _ ≤ _ := mul_le_mul (le_mul_of_one_le_right hf (one_le_pow₀ (r_one n))) hm'
          (by positivity) (by positivity)

end PositiveInterpolation.Window
