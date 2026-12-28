import PositiveInterpolation.Pair
import Mathlib.Analysis.NormedSpace.MultipliableUniformlyOn
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Locally uniform products. We only need a summable majorant, so the
same proof applies after removing a pair, even in the presence of zeros. -/
noncomputable section
namespace PositiveInterpolation.Window.Paired
open Set Filter Topology

def FiniteMass (m : ℝ → ℕ) : Prop := Summable fun x => (m x:ℝ) * qWeight 0 x
def omitPair (m : ℝ → ℕ) (y x : ℝ) := if x = y then 0 else m x

variable {m : ℝ → ℕ} {b : ℝ} {z : ℂ} (hb : 0 < b) (hm : FiniteMass m)
include hm

theorem FiniteMass.omit (y : ℝ) : FiniteMass (omitPair m y) := by
  apply Summable.of_nonneg_of_le _ _ hm
  · exact fun x => mul_nonneg (by positivity) (weight_pos _ _).le
  · intro x
    apply mul_le_mul_of_nonneg_right _ (weight_pos _ _).le
    exact Nat.cast_le.mpr (by unfold omitPair; split <;> simp)

include hb

theorem uniform : HasProdLocallyUniformlyOn (piece m b) (product m b) (wide b) := by
  apply hasProdLocallyUniformlyOn_of_forall_compact (wide_open b)
  intro K hK hc
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (continuousOn_id (s := K))
  have hs := Summable.mul_left (major b C) hm
  have ht := hs.hasProdUniformlyOn_one_add (f := fun x z => piece m b x z - 1) hc
    (Eventually.of_forall (fun x z hz => piece_bound hb (hK hz) (hC z hz) x))
    (fun x => ((piece_diff hb x).continuousOn.mono hK).sub continuousOn_const)
  simpa only [add_sub_cancel, product] using ht

theorem hasProduct (hz : z ∈ wide b) :
    HasProd (fun x => piece m b x z) (product m b z) :=
  (uniform hb hm).hasProd hz

theorem regular : DifferentiableOn ℂ (product m b) (wide b) := by
  have ht := hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp (uniform hb hm)
  apply ht.differentiableOn _ (wide_open b)
  exact Eventually.of_forall fun _ => DifferentiableOn.fun_finset_prod (fun x _ => piece_diff hb x)

theorem bounded (hz : z ∈ wide b) : ‖product m b z‖ ≤ 1 := by
  have ht : Tendsto (fun s : Finset ℝ => ∏ x ∈ s, piece m b x z) atTop
      (𝓝 (product m b z)) := hasProduct hb hm hz
  apply le_of_tendsto ht.norm
  filter_upwards with s
  rw [norm_prod]
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun x _ => piece_le hb hz x)

theorem nonzero (hz : z ∈ wide b) (h : ∀ x, piece m b x z ≠ 0) :
    product m b z ≠ 0 := by
  have hs : Summable (fun x => ‖piece m b x z - 1‖) :=
    (Summable.mul_left (major b ‖z‖) hm).of_nonneg_of_le (fun _ => norm_nonneg _)
      (piece_bound hb hz le_rfl)
  simpa only [add_sub_cancel,product] using
    tprod_one_add_ne_zero_of_summable (f := fun x => piece m b x z - 1)
      (by simpa only [add_sub_cancel]) hs

/-- Split off a finite factor by multiplying two convergent products.
No division by a possibly vanishing value occurs. -/
theorem extract (hz : z ∈ wide b) (y : ℝ) :
    product m b z = piece m b y z * product (omitPair m y) b z := by
  have h := (hasProd_ite_eq y (piece m b y z)).mul (hasProduct hb (hm.omit y) hz)
  have he : (fun x => (if x = y then piece m b y z else 1) * piece (omitPair m y) b x z) =
      fun x => piece m b x z := by
    funext x
    by_cases hx : x = y <;> simp [hx,piece,omitPair]
  rw [he] at h
  exact (hasProduct hb hm hz).unique h

end PositiveInterpolation.Window.Paired
