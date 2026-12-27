import PositiveInterpolation.Zeros
import Mathlib.Analysis.PSeries

noncomputable section
namespace PositiveInterpolation
open Real Finset

/-- Enumerate the positive nodes with repetitions. Zero entries are ignored.
Only the integer unit intervals in (6.1) are needed. -/
structure Data (a : ℕ → ℝ) (D δ : ℝ) : Prop where
  gap : 0 < δ
  density : 0 < D
  nodes : ∀ i, a i = 0 ∨ δ ≤ a i
  count : ∀ (k : ℕ) (s : Finset ℕ),
    (∀ i ∈ s, a i ≠ 0 ∧ (k : ℝ) ≤ a i ∧ a i ≤ k+1) →
    (s.card : ℝ) ≤ D * log (2+k)

def low (b D : ℝ) := b * π * D * log 2
def tailTerm (k : ℕ) := 1 / (k : ℝ) ^ (3/2 : ℝ)
def high (b D : ℝ) := 4 * D * (b * π / 2)^2 * ∑' k, tailTerm k

theorem log_bound {k : ℝ} (hk : 1 ≤ k) :
    log (2+k) ≤ 4 * k ^ (1/2 : ℝ) := by
  have hp : 0 < k := by linarith
  have hl := log_le_log (by linarith : 0 < 2+k) (by linarith : 2+k ≤ 3*k)
  rw [log_mul (by norm_num) hp.ne'] at hl
  linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3),
    log_le_rpow_div hp.le (by norm_num : (0 : ℝ) < 1/2),
    one_le_rpow hk (by norm_num : (0 : ℝ) ≤ 1/2)]

variable {a : ℕ → ℝ} {b D δ : ℝ}

theorem block (hb : 0 < b) (d : Data a D δ) (k : ℕ) (s : Finset ℕ)
    (hs : ∀ i ∈ s, a i ≠ 0 ∧ (k : ℝ) ≤ a i ∧ a i ≤ k+1) :
    ∑ i ∈ s, cost (b * shifts a i) ≤
    (if k = 0 then low b D / δ else 0) + 4 * D * (b * π / 2)^2 * tailTerm k := by
  have hd := d.density
  have hδ := d.gap
  have hn := d.count k s hs
  by_cases h : k = 0
  · subst k
    simp only [Nat.cast_zero, add_zero] at hn
    rw [if_pos rfl]
    apply le_add_of_le_of_nonneg _ (by unfold tailTerm; positivity)
    calc
      _ ≤ ∑ _i ∈ s, b * π / δ := by
        apply sum_le_sum
        intro i hi
        have hi' := (d.nodes i).resolve_left (hs i hi).1
        have hp := hδ.trans_le hi'
        apply (min_le_left _ _).trans
        unfold shifts
        rw [abs_of_pos (by positivity : 0 < b * (π / (2*a i)))]
        convert div_le_div_of_nonneg_left (by positivity : 0 ≤ b*π) hδ hi' using 1
        ring
      _ = (s.card : ℝ) * (b * π / δ) := by simp
      _ ≤ D * log 2 * (b * π / δ) := mul_le_mul_of_nonneg_right hn (by positivity)
      _ = _ := by unfold low; ring
  · rw [if_neg h, zero_add]
    have hk : 1 ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    have hp : 0 < (k : ℝ) := by linarith
    calc
      _ ≤ ∑ _i ∈ s, (b*π/2 / k)^2 := by
        apply sum_le_sum
        intro i hi
        have hi' := (hs i hi).2.1
        have hp' := hp.trans_le hi'
        apply (min_le_right _ _).trans
        apply pow_le_pow_left₀ (by unfold shifts; positivity)
        unfold shifts
        convert div_le_div_of_nonneg_left (by positivity : 0 ≤ b*π/2) hp hi' using 1
        ring
      _ = (s.card : ℝ) * (b*π/2 / k)^2 := by simp
      _ ≤ D * (4 * (k : ℝ) ^ (1/2 : ℝ)) * (b*π/2 / k)^2 :=
        mul_le_mul_of_nonneg_right (hn.trans (mul_le_mul_of_nonneg_left
          (log_bound hk) hd.le)) (sq_nonneg _)
      _ = _ := by
        unfold tailTerm
        rw [div_pow, show (k : ℝ) ^ (1/2 : ℝ) = (k : ℝ)^2 / (k : ℝ)^(3/2 : ℝ) by
          rw [← Real.rpow_two, ← Real.rpow_sub hp]; norm_num]
        field_simp

theorem budget_bound (hb : 0 < b) (d : Data a D δ) (n : ℕ) :
    budget b (shifts a) n ≤ low b D / δ + high b D := by
  classical
  let s := (range n).filter fun i => a i ≠ 0
  let g := fun i => ⌊a i⌋₊
  let t := insert 0 (s.image g)
  have hm : ∀ i ∈ s, g i ∈ t := fun i hi => mem_insert_of_mem (mem_image_of_mem g hi)
  have hd := d.density
  have hs : Summable tailTerm := summable_one_div_nat_rpow.mpr (by norm_num)
  have he : budget b (shifts a) n = ∑ i ∈ s, cost (b * shifts a i) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    have hz : a i = 0 := by by_contra h; exact hn (mem_filter.mpr ⟨hi,h⟩)
    simp [shifts, hz, cost]
  rw [he, ← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ k ∈ t, ((if k = 0 then low b D / δ else 0) +
          4 * D * (b*π/2)^2 * tailTerm k) := by
      apply sum_le_sum
      intro k _
      apply block hb d
      intro i hi
      obtain ⟨his,hik⟩ := mem_filter.mp hi
      have hn := (mem_filter.mp his).2
      have hp := d.gap.le.trans ((d.nodes i).resolve_left hn)
      rw [← hik]
      exact ⟨hn, Nat.floor_le hp, (Nat.lt_floor_add_one _).le⟩
    _ ≤ _ := by
      rw [sum_add_distrib, sum_ite_eq', if_pos (show 0 ∈ t by simp [t]), ← mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (hs.sum_le_tsum t (fun i _ => by unfold tailTerm; positivity)) (by positivity))

end PositiveInterpolation
