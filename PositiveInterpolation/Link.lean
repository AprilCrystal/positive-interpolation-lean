import PositiveInterpolation.OneStep

/-! Transfer (6.6) and the boundary hypotheses of Lemma 6.10 to the exact
packet input of the support theorem. Node ownership is fixed across labels. -/
noncomputable section
namespace PositiveInterpolation.Window
open Real Strip Filter Topology
open scoped ContDiff

def multiplier (b P D R : ℝ) (j : ℕ) :=
  momentConst b j * exp (b^2) * P * D * exp 4 * R
def normalize (k : ℕ → ℝ) := 1 + |k 0|
def coeffD (k : ℕ → ℝ) (j : ℕ) := if j = 0 then 1 else |k j|
def adjusted (k N : ℕ → ℝ) (l : ℕ) := normalize k * N l

theorem norm_ge (k : ℕ → ℝ) : 1 ≤ normalize k := by
  unfold normalize; linarith [abs_nonneg (k 0)]

theorem coeff_le (k : ℕ → ℝ) (j : ℕ) : k j ≤ coeffD k j * normalize k := by
  by_cases hj : j = 0
  · subst j; simp [coeffD,normalize]; linarith [le_abs_self (k 0)]
  · rw [coeffD, if_neg hj]
    exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (norm_ge k))

/-- Inputs are the nodal function and its order, unit contour bounds,
ordinary Cauchy identities, and the input decay estimate (6.6). -/
structure Family {J : Type*} (f : J → ℝ → ℝ) (m : ℝ → ℕ)
    (a b P D R : ℝ) (M : ℕ) (N : ℕ → ℝ) where
  S : ℤ → Set ℂ
  U : ℂ → ℂ
  L : ∀ n, Boundary (S n) P
  Mn : ℤ → ℝ
  nonneg : ∀ l, 0 ≤ N l
  data : ∀ n, 0 ≤ Mn n
  ibp : ∀ l n, Mn n ≤ N l / r n ^ l
  bounds : ∀ n t, Control (S n) U (transform (asC (f t))) n M a b D R (Mn n)
  order : ∀ γ, 0 < m γ → (m γ : ℕ∞) ≤ analyticOrderAt U (node γ)
  owner : ℝ → ℤ
  inside : ∀ γ, 0 < m γ → ∀ t u,
    cauchy (L (owner γ)) (datum (owner γ) u (transform (asC (f t)))) =ᶠ[𝓝 (node γ)]
      datum (owner γ) u (transform (asC (f t)))
  outside : ∀ γ, 0 < m γ → ∀ n, n ≠ owner γ → ∀ t u,
    cauchy (L n) (datum n u (transform (asC (f t)))) =ᶠ[𝓝 (node γ)] datum n u 0

variable {J : Type*} {f : J → ℝ → ℝ} {m : ℝ → ℕ}
  {a B C A P D R : ℝ} {M : ℕ} {N : ℕ → ℝ} {E : Set ℝ}

theorem Family.packets (fam : Family f m a (rate a B C) P D R M N)
    (ha : 0 < a) (hb : a < B) (hc : 1 ≤ C) (hA : 1 ≤ A) :
    let k := multiplier (rate a B C) P D R
    ∀ u, centers E C A M u → ∃ mass, ∀ t, ∃ v,
      Batches v u mass a B C A M (adjusted k N) (coeffD k) ∧ Interpolates v m (f t) := by
  intro k u hu
  let mass := fun n => normalize k * exp (a*|u n|) * r n ^ M * fam.Mn n
  refine ⟨mass, fun t => ?_⟩
  let F := transform (asC (f t))
  let v := fun n => lift (spectral (fam.L n) fam.U F n (u n)) (u n)
  have hk : 0 < normalize k := zero_lt_one.trans_le (norm_ge _)
  have hm (n) := fam.data n
  have bpos : 0 < rate a B C := by unfold rate; nlinarith
  refine ⟨v, ⟨ha,hb,hc,hA,fun l => mul_nonneg hk.le (fam.nonneg l),?_,?_,
    fun n => (hu n).1,?_,?_,?_,?_⟩,?_⟩
  · intro j; unfold coeffD; split <;> positivity
  · simp [coeffD]
  · intro n
    have := rp n
    have := hm n
    unfold mass; positivity
  · intro l n
    have := rp n
    unfold mass adjusted
    apply (mul_le_mul_of_nonneg_left (fam.ibp l n)
      (by positivity : 0 ≤ normalize k * exp (a*|u n|) * r n ^ M)).trans_eq
    ring
  · exact fun n => lift_smooth ((fam.bounds n t).packet (fam.L n) (u n)) _
  · intro j n x
    have := rp n
    have := hm n
    apply ((fam.bounds n t).estimate (fam.L n) (u n) x j).trans
    change k j * _ * _ * _ * _ ≤ _
    calc
      _ ≤ (coeffD k j * normalize k) * exp (a*|u n|) * r n ^ (M+j) * fam.Mn n *
          exp (-(rate a B C * |x-u n|)) := by
            gcongr; exact coeff_le k j
      _ = _ := by unfold mass; rw [pow_add]; ring
  · intro γ hγ
    have he := fam.order γ hγ
    have hz : fam.U (node γ) = 0 := apply_eq_zero_of_analyticOrderAt_ne_zero
      (ne_of_gt ((ENat.coe_lt_coe.mpr hγ).trans_le he))
    have ho (n) : node γ ∉ fam.S n := fun e => (fam.bounds n t).avoids _ e hz
    have hband : |(node γ).re| < rate a B C := by simpa using bpos
    refine ⟨fam.owner γ, he.trans ((fam.bounds _ t).jets _ _ hband (ho _) _
      (fam.inside γ hγ t _)), ?_⟩
    intro n hn
    simpa using he.trans ((fam.bounds n t).jets (fam.L n) (u n) hband (ho n) 0
      (fam.outside γ hγ n hn t _))
end PositiveInterpolation.Window
