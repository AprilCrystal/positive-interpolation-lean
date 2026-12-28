import PositiveInterpolation.Seminorm

/-! Summation in the weighted spaces of Definition 6.1. -/
noncomputable section
namespace PositiveInterpolation.Window
open Strip Real
open scoped ContDiff

variable {J : Type*} {a : ℝ} {v : ℕ → J → ℝ → ℝ}

def series (v : ℕ → J → ℝ → ℝ) (t : J) (x : ℝ) := ∑' n, v n t x

theorem plain_bound (h : ∀ n, Decays a (v n)) (t : J) (j n : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ j (v n t) x‖ ≤ seminorm a (v n) j := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have ha := (h n).pos
  exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_exp
    (by positivity : 0 ≤ a*|x|))).trans ((h n).within t j j le_rfl x)

/-- Take all derivatives termwise, preserving the original supremum over
labels and lower derivative orders. -/
theorem decays_series (h : ∀ n, Decays a (v n))
    (hs : ∀ j, Summable fun n => seminorm a (v n) j) :
    Decays a (series v) ∧ ∀ j, seminorm a (series v) j ≤ ∑' n, seminorm a (v n) j := by
  have hd (t : J) (n) := (h n).smooth t
  have hbd (t : J) (j n : ℕ) (x : ℝ) (_ : (j : ℕ∞) ≤ ⊤) :=
    plain_bound h t j n x
  refine decays_of_bounds (h 0).pos (fun t => ?_)
    (fun j => tsum_nonneg fun n => (h n).nonneg j) ?_
  · exact contDiff_tsum (N := ⊤) (hd t) (fun j _ => hs j) (hbd t)
  intro t j i hi x
  have hn : Summable fun n => ‖iteratedFDeriv ℝ i (v n t) x‖ :=
    (hs i).of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => plain_bound h t i n x)
  unfold series
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedFDeriv_tsum_apply (N := ⊤) (hd t) (fun k _ => hs k) (hbd t) le_top x]
  apply (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hn) (exp_pos _).le).trans
  rw [← tsum_mul_left]
  apply (hn.mul_left _).tsum_le_tsum _ (hs j)
  intro n
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact (h n).within t j i hi x

/-- In fact only the zeroth seminorm is needed for passage of all jets. -/
theorem series_jets (h : ∀ n, Decays a (v n))
    (hs : Summable fun n => seminorm a (v n) 0) (t : J) (γ : ℝ) (j : ℕ) :
    HasSum (fun n => jet j (node γ) (asC (v n t))) (jet j (node γ) (asC (series v t))) := by
  have he : asC (series v t) = fun x => ∑' n, asC (v n t) x := by
    funext x
    exact Complex.ofReal_tsum _
  rw [he]
  exact jet_hasSum (h 0).pos (fun n => (h n).fast t) hs (node_re _) j

theorem series_support {E : Set ℝ} (he : IsClosed E) (hv : ∀ n t, tsupport (v n t) ⊆ E)
    (t : J) : tsupport (series v t) ⊆ E := by
  apply closure_minimal _ he
  intro x hx
  by_contra hn
  have hvx (n) : v n t x = 0 := by
    by_contra h
    exact hn (hv n t (subset_closure h))
  exact hx (by simp [series,hvx])

end PositiveInterpolation.Window
