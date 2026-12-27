import PositiveInterpolation.Levels

noncomputable section
namespace PositiveInterpolation.Window
open Strip Real
open scoped ContDiff

variable {J : Type*} {f : J → ℝ → ℝ} {m : ℝ → ℕ} {N : ℕ → ℝ}
  {a b R P D : ℝ} {M : ℕ}

private theorem shifted_fast {v : ℝ → ℂ} {u K : ℝ} (hb : 0 < b)
    (hv : Continuous v) (he : ∀ x, ‖v x‖ ≤ K * exp (-(b*|x-u|))) :
    Fast v b (|K| * exp (b*|u|)) := by
  refine ⟨hb,by positivity,hv,fun x => (he x).trans ?_⟩
  rw [mul_assoc,← exp_add]
  have h : |x| ≤ |x-u|+|u| := by simpa using abs_add_le (x-u) u
  exact mul_le_mul (le_abs_self _) (exp_le_exp.mpr (by nlinarith)) (exp_pos _).le (abs_nonneg _)

theorem Family.one (fam : Family f m a b P D R M N) (n : ℤ) (u : ℝ)
    (hf : ∀ t, ∃ C, Fast (asC (f t)) a C) :
    ∃ v : J → ℝ → ℂ, ∀ t, ContDiff ℝ ∞ (v t) ∧
      (∀ γ j, j < m γ → iteratedDeriv j (transform (v t)) (node γ) =
        if n = fam.owner γ then iteratedDeriv j (transform (asC (f t))) (node γ) else 0) ∧
      (∀ j x, ‖iteratedDeriv j (v t) x‖ ≤
        multiplier b P D R j * exp (a*|u|) * r n ^ (M+j) * fam.Mn n * exp (-(b*|x-u|))) := by
  let v := fun t => lift (spectral (fam.L n) fam.U (transform (asC (f t))) n u) u
  refine ⟨v,fun t => ?_⟩
  have c := fam.bounds n t
  have hs := lift_smooth (c.packet (fam.L n) u) u
  refine ⟨hs,?_,fun j x => c.estimate _ u x j⟩
  have hv := shifted_fast (u := u) (c.pos.trans c.wide) hs.continuous
    (K := multiplier b P D R 0 * exp (a*|u|) * r n ^ (M+0) * fam.Mn n)
    (fun x => by simpa only [iteratedDeriv_zero] using c.estimate (fam.L n) u x 0)
  obtain ⟨_,ht⟩ := hf t
  intro γ j hj
  have hγ : 0 < m γ := by omega
  have ho := fam.order γ hγ
  have hz := apply_eq_zero_of_analyticOrderAt_ne_zero
    (ne_of_gt ((ENat.coe_lt_coe.mpr hγ).trans_le ho))
  have hn : node γ ∉ fam.S n := fun h => c.avoids _ h hz
  have hb : |(node γ).re| < b := by simpa using c.pos.trans c.wide
  have hm := (ENat.coe_le_coe.mpr (show j+1 ≤ m γ from hj)).trans ho
  split
  · next he =>
      rw [← hv.jet_eq (node_re γ),← ht.jet_eq (node_re γ)]
      apply jet_eq_of_order hv ht (node_re γ)
      apply hm.trans
      apply c.jets _ u hb hn
      rw [he]
      exact fam.inside γ hγ t u
  · next he =>
      apply vanishes (hv.analytic (node_re γ))
      simpa using hm.trans (c.jets (fam.L n) u hb hn 0 (fam.outside γ hγ n he t u))

/-- Lemma 6.10. The contour mass is the supremum over all labels and all
points on the rectangle, with zero included for the empty family. -/
theorem StripData.interpolate (s : StripData m a b R M)
    (hn : ∀ j, 0 ≤ N j) (hf : ∀ t, Input (f t) a N) (n : ℤ) (u : ℝ) :
    let Mn := sSup (values f (s.levels.box s.pos n).rim)
    ∃ v : J → ℝ → ℂ, ∀ t, ContDiff ℝ ∞ (v t) ∧
      (∀ γ j, j < m γ → iteratedDeriv j (transform (v t)) (node γ) =
        if n = s.levels.owner γ then iteratedDeriv j (transform (asC (f t))) (node γ) else 0) ∧
      (∀ j x, ‖iteratedDeriv j (v t) x‖ ≤ multiplier b (Box.cost (a/2)) 2 R j *
        exp (a*|u|) * r n ^ (M+j) * Mn * exp (-(b*|x-u|))) :=
  (s.contours.family hn hf).one n u (fun t => ⟨N 0,by simpa using (hf t).fast 0⟩)

end PositiveInterpolation.Window
