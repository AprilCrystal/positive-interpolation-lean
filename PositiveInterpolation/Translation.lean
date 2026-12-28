import PositiveInterpolation.Seminorm

/-! The center T in (6.2) and (6.4). The common correction is transported
by the same real triangular matrix for every label. -/
noncomputable section
namespace PositiveInterpolation.Window
open Strip Real MeasureTheory Set Finset

def roomAt (E : Set ℝ) (C T : ℝ) :=
  ∀ L : ℝ, 1 ≤ L → ∃ u : ℝ, |u-T| ≤ C*L ∧ Icc (u-L/2) (u+L/2) ⊆ E

def recenter {J : Type*} (T : ℝ) (f : J → ℝ → ℝ) : J → ℝ → ℝ :=
  fun t x => f t (T+x)

def place {J : Type*} (T : ℝ) (f : J → ℝ → ℝ) : J → ℝ → ℝ :=
  fun t x => f t (x-T)

variable {J : Type*} {f g : J → ℝ → ℝ} {a B C T : ℝ} {E : Set ℝ}

@[simp] theorem recenter_zero (f : J → ℝ → ℝ) : recenter 0 f = f := by
  funext t x; simp [recenter]

theorem roomAt.center (hr : roomAt E C T) : room ((fun x => T+x) ⁻¹' E) C := by
  intro L hL
  obtain ⟨u,hu,he⟩ := hr L hL
  refine ⟨u-T,hu,?_⟩
  intro x hx
  apply he
  change u-L/2 ≤ T+x ∧ T+x ≤ u+L/2
  constructor <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2]

@[simp] theorem place_recenter (T : ℝ) (f : J → ℝ → ℝ) :
    place T (recenter T f) = f := by
  funext t x; simp [place,recenter]

@[simp] theorem recenter_place (T : ℝ) (f : J → ℝ → ℝ) :
    recenter T (place T f) = f := by
  funext t x; simp [place,recenter]

theorem place_support (he : IsClosed E) (hg : ∀ t, tsupport (g t) ⊆ (fun x => T+x) ⁻¹' E)
    (t : J) : tsupport (place T g t) ⊆ E := by
  apply closure_minimal _ he
  intro x hx
  have h : T + (x-T) ∈ E := hg t (subset_closure (show x-T ∈ Function.support (g t) from hx))
  simpa using h

theorem Decays.recentered (hf : Decays a f) (T : ℝ) :
    Decays a (recenter T f) ∧
    ∀ j, seminorm a (recenter T f) j ≤ exp (a*|T|) * seminorm a f j := by
  refine decays_of_bounds hf.pos (fun t => (hf.smooth t).comp
    (contDiff_const.add contDiff_id)) (fun j => mul_nonneg (exp_pos _).le (hf.nonneg _)) ?_
  intro t j i hi x
  unfold recenter
  rw [iteratedDeriv_comp_const_add]
  have h : |x| ≤ |T| + |T+x| := by simpa using abs_add_le (-T) (T+x)
  apply le_trans _ (mul_le_mul_of_nonneg_left (hf.within t j i hi (T+x)) (exp_pos _).le)
  rw [← mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by rw [← mul_add]
                                                       exact mul_le_mul_of_nonneg_left h hf.pos.le))
    (norm_nonneg _)

theorem Decays.placed (hf : Decays a f) (T : ℝ) : Decays a (place T f) := by
  rw [show place T f = recenter (-T) f by funext t x; simp [place,recenter,sub_eq_add_neg,add_comm]]
  exact (hf.recentered _).1

def weightT (T : ℝ) (j i : ℕ) : ℝ := (j.choose i:ℝ) * T^(j-i)
def shiftCorrection (T : ℝ) (c : ℕ → ℝ) (j : ℕ) :=
  ∑ i ∈ range (j+1), weightT T j i * c i

/-- Compute the full translation formula using the binomial expansion
inside the moment integral. -/
theorem shift_jet {v : ℝ → ℂ} {K : ℝ} (h : Fast v a K) (T : ℝ)
    (γ : ℝ) (j : ℕ) :
    jet j (node γ) (fun x => v (x-T)) = Complex.exp (node γ * T) *
      ∑ i ∈ range (j+1), (weightT T j i:ℂ) * jet i (node γ) v := by
  let F := fun (i : ℕ) (x : ℝ) =>
    (weightT T j i:ℂ) * (kernelJ i (node γ) x * v x)
  have hi (i) (_ : i ∈ range (j+1)) : Integrable (F i) :=
    (h.jet_int (node_re γ) i).const_mul _
  have he (i) : (weightT T j i:ℂ) * jet i (node γ) v = ∫ x, F i x := by
    rw [jet_def,← integral_const_mul]
  rw [jet_def,← integral_add_right_eq_self _ T]
  simp_rw [he]
  rw [← integral_finset_sum _ hi,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [kernelJ,add_sub_cancel_right,Complex.ofReal_add,mul_add,Complex.exp_add,add_pow,
    sum_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [F,kernelJ,weightT,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow]
  ring

theorem translate_data {m : ℝ → ℕ} {c : ℕ → ℝ} (hp : Decays B g) (hf : Decays a f)
    (he : ∀ t γ j, j < m γ → jet j (node γ) (asC (g t)) - jet j (node γ) (asC (f t)) =
      if γ = 0 then (c j:ℂ) else 0) (T : ℝ) (t : J) (γ : ℝ) (j : ℕ) (hj : j < m γ) :
    iteratedDeriv j (transform (asC (place T g t)) - transform (asC (place T f t))) (node γ) =
      if γ = 0 then (shiftCorrection T c j:ℂ) else 0 := by
  have h₁ := (hp.placed T).fast t
  have h₂ := (hf.placed T).fast t
  rw [iteratedDeriv_sub (h₁.analytic (node_re γ)).contDiffAt (h₂.analytic (node_re γ)).contDiffAt,
    ← h₁.jet_eq (node_re γ),← h₂.jet_eq (node_re γ)]
  change jet j (node γ) (fun x => asC (g t) (x-T)) -
    jet j (node γ) (fun x => asC (f t) (x-T)) = _
  rw [shift_jet (hp.fast t),shift_jet (hf.fast t),← mul_sub,← sum_sub_distrib]
  have hh (i) (hi : i ∈ range (j+1)) := he t γ i (by have := mem_range.mp hi; omega)
  simp_rw [← mul_sub]
  by_cases hγ : γ = 0
  · rw [if_pos hγ,show Complex.exp (node γ * T) = 1 by simp [hγ,node],
      one_mul,shiftCorrection,Complex.ofReal_sum]
    apply sum_congr rfl
    intro i hi
    rw [hh i hi,if_pos hγ,Complex.ofReal_mul]
  · rw [if_neg hγ,sum_eq_zero, mul_zero]
    intro i hi
    rw [hh i hi,if_neg hγ,mul_zero]

end PositiveInterpolation.Window
