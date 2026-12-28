import PositiveInterpolation.Counting

/-! A discrete convolution bound used for both (6.5) and Lemma 6.8. -/
noncomputable section
namespace PositiveInterpolation.Window
open Real Finset

def qWeight (n : ℤ) (x : ℝ) := 1 / (2+|x-n|)^2
theorem weight_pos (n : ℤ) (x : ℝ) : 0 < qWeight n x := by unfold qWeight; positivity

def shell (k : ℤ) := 1 / r k ^ (3/2:ℝ)
theorem shell_pos (k : ℤ) : 0 < shell k := by have := rp k; unfold shell; positivity

theorem shell_sum : Summable shell := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hs : Summable (fun n : ℕ => shell n) := by
    have he : Summable (fun n : ℕ => 1 / ((n:ℝ)+2) ^ (3/2:ℝ)) := by
      simpa using (summable_nat_add_iff 2).mpr
        (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2))
    simpa [shell,r,add_comm] using he
  exact ⟨hs,by simpa [shell,r] using hs⟩

def massConst (D : ℝ) := 20*D * ∑' k, shell k

theorem mass_nonneg {D : ℝ} (h : 0 < D) : 0 ≤ massConst D :=
  mul_nonneg (by positivity) (tsum_nonneg fun k => (shell_pos k).le)

theorem half_log (n : ℤ) : 1/2 ≤ log (r n) := by
  apply le_trans _ (Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (show 2 ≤ r n by unfold r; linarith [abs_nonneg (n:ℝ)]))
  linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]

theorem radius_add (n k : ℤ) : r (n+k) ≤ r n * r k := by
  unfold r
  push_cast
  nlinarith [abs_add_le (n:ℝ) (k:ℝ),abs_nonneg (n:ℝ),abs_nonneg (k:ℝ)]

theorem log_add_radius (n k : ℤ) : log (r (n+k)) ≤ 5*log (r n) * r k ^ (1/2:ℝ) := by
  apply (Real.log_le_log (rp _) (radius_add n k)).trans
  rw [Real.log_mul (rp _).ne' (rp _).ne']
  have hs := one_le_rpow (r_one k) (by norm_num : (0:ℝ) ≤ 1/2)
  have ht := log_le_rpow_div (rp k).le (by norm_num : (0:ℝ) < 1/2)
  nlinarith [half_log n]

theorem weight_cell {n k : ℤ} {x : ℝ} (hx : ⌊x⌋-n = k) :
    qWeight n x ≤ 4 / r k ^ 2 := by
  have hr := rp k
  have ha : r k ≤ 2*(2+|x-n|) := by
    unfold r
    rw [← hx, Int.cast_sub]
    have hl := Int.floor_le x
    have hh := Int.lt_floor_add_one x
    have hs := abs_le.mp (le_refl |x-n|)
    have he : |(⌊x⌋:ℝ) - (n:ℝ)| ≤ 1+|x-n| :=
      abs_le.mpr (by constructor <;> linarith [hs.1, hs.2])
    linarith [abs_nonneg (x-(n:ℝ))]
  unfold qWeight
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_le_pow_left₀ hr.le ha 2]

variable {m : ℝ → ℕ} {D : ℝ}

theorem cell_bound (h : Census m D) (n k : ℤ) (s : Finset ℝ)
    (hs : ∀ x ∈ s, ⌊x⌋-n = k) :
    ∑ x ∈ s, (m x:ℝ) * qWeight n x ≤ (20*D*log (r n)) * shell k := by
  have hr := rp k
  have hd := h.density
  have hc := h.unit (n+k) s (by
    intro x hx
    rw [show n+k = ⌊x⌋ by have := hs x hx; omega]
    exact ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩)
  rw [Nat.cast_sum] at hc
  calc
    _ ≤ ∑ x ∈ s, (m x:ℝ) * (4 / r k ^ 2) :=
      sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (weight_cell (hs x hx)) (by positivity)
    _ ≤ D * (5 * log (r n) * r k ^ (1/2:ℝ)) * (4 / r k ^ 2) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        (hc.trans (mul_le_mul_of_nonneg_left (log_add_radius n k) hd.le)) (by positivity)
    _ = _ := by
      unfold shell
      have he : r k ^ (1/2:ℝ) = r k ^ 2 / r k ^ (3/2:ℝ) := by
        rw [← rpow_two,← rpow_sub hr]; norm_num
      rw [he]
      field_simp
      ring

/-- The same estimate works for every finite truncation, including
nonsymmetric ones and truncations through the middle of a cluster. -/
theorem mass_bound (h : Census m D) (n : ℤ) (s : Finset ℝ) :
    ∑ x ∈ s, (m x:ℝ) * qWeight n x ≤ massConst D * log (r n) := by
  let g := fun x : ℝ => ⌊x⌋-n
  have hm : ∀ x ∈ s, g x ∈ s.image g := fun _ hx => mem_image_of_mem _ hx
  have hD := h.density
  have hl := log_nonneg (r_one n)
  rw [← sum_fiberwise_of_maps_to hm]
  apply (sum_le_sum (g := fun k => (20*D*log (r n))*shell k)
    (fun k _ => cell_bound h n k _ (fun _ hx => (mem_filter.mp hx).2))).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left
    (shell_sum.sum_le_tsum (s.image g) (fun k _ => (shell_pos k).le))
    (by positivity : 0 ≤ 20*D*log (r n))).trans_eq
  unfold massConst; ring

theorem weight_summable (h : Census m D) (n : ℤ) :
    Summable fun x => (m x:ℝ) * qWeight n x :=
  summable_of_sum_le (fun x => mul_nonneg (by positivity) (weight_pos n x).le) (mass_bound h n)

end PositiveInterpolation.Window
