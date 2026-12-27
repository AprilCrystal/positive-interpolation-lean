import PositiveInterpolation.Sums

noncomputable section
namespace PositiveInterpolation.Window
open Real Filter Topology
open scoped ContDiff

def keep (p : ℤ → ℝ → ℝ) (u : ℤ → ℝ) (A : ℝ) (M : ℕ) (n : ℤ) :=
  cut (width M A n) (u n) * p n
def tail (p : ℤ → ℝ → ℝ) (u : ℤ → ℝ) (A : ℝ) (M : ℕ) (n : ℤ) :=
  p n - keep p u A M n

def sizeAt (a B C H : ℝ) (M : ℕ) (N : ℕ → ℝ) (l : ℕ) (n : ℤ) (u x : ℝ) :=
  exp H * (N l / r n ^ l) * r n ^ M * exp (a*|u| - rate a B C * |x-u|)

variable {a B C A H : ℝ} {M : ℕ} {p : ℤ → ℝ → ℝ} {u : ℤ → ℝ}
  {N D T : ℕ → ℝ}

/-- H stands for the full exponent H₀/δ. N l includes the integration-by-parts
constant in (6.6) times the input norm of order l. -/
structure Prepared (p : ℤ → ℝ → ℝ) (u : ℤ → ℝ) (a B C A H : ℝ) (M : ℕ)
    (N D : ℕ → ℝ) : Prop where
  ha : 0 < a
  hB : a < B
  hC : 1 ≤ C
  hA : 1 ≤ A
  hN : ∀ l, 0 ≤ N l
  hD : ∀ j, 0 ≤ D j
  center : ∀ n, |u n| ≤ C * width M A n
  pos : ∀ n x, 0 ≤ p n x
  reg : ∀ n, ContDiff ℝ ∞ (p n)
  bound : ∀ j l n x, ‖iteratedDeriv j (p n) x‖ ≤
    D j * r n ^ j * sizeAt a B C H M N l n (u n) x

theorem rescale {j l : ℕ} {n : ℤ} {v x d g e Z Y : ℝ}
    (hN : 0 ≤ N l) (hZ : 0 ≤ Z)
    (hi : Y ≤ Z * r n ^ j * sizeAt a B C H M N l n v x)
    (hg : d*|x| + a*|v| - rate a B C * |x-v| ≤ g)
    (hs : exp g * r n^(M+j) / r n^l ≤ exp e * decay n) :
    exp (d*|x|) * Y ≤ Z * exp (H+e) * N l * decay n := by
  have hr := rp n
  apply (mul_le_mul_of_nonneg_left hi (exp_pos _).le).trans
  unfold sizeAt
  calc
    _ = Z * exp H * N l *
      (exp (d*|x| + a*|v| - rate a B C * |x-v|) * r n^(M+j) / r n^l) := by
        rw [pow_add, exp_sub, exp_sub, exp_add]; ring
    _ ≤ Z * exp H * N l * (exp e * decay n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact le_trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hg) (by positivity)) (by positivity)) hs
    _ = _ := by rw [exp_add]; ring

def good (T : ℕ → ℝ) := (∀ i, 0 ≤ T i) ∧
    ∀ (j : ℕ) (L u x : ℝ), 1 ≤ L → ‖iteratedDeriv j (cut L u) x‖ ≤ T j

theorem leib_pos (ht : good T) (hd : ∀ j, 0 ≤ D j) (j : ℕ) : 0 ≤ leib T D j :=
  Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by positivity) (ht.1 i)) (hd _)

variable (h : Prepared p u a B C A H M N D) (ht : good T)
include h ht

theorem Prepared.keep_bound (j l : ℕ) (n : ℤ) (x : ℝ) :
    ‖iteratedDeriv j (keep p u A M n) x‖ ≤
      leib T D j * r n ^ j * sizeAt a B C H M N l n (u n) x := by
  have hn := h.hN l
  have hr := rp n
  exact cut_product (h.reg n) ht.1 h.hD
    (fun i => ht.2 i _ _ x (width_one h.hA M n)) (fun i => h.bound i l n x)
    (by unfold sizeAt; positivity) j

theorem Prepared.kept : Controlled (keep p u A M) B
    (fun j => leib T D j * exp (H+(a+B)*C*A) * N (j+loss M a B C)) := by
  refine ⟨(h.ha.trans h.hB).le, fun n => (cut_smooth _ _).mul (h.reg n), ?_⟩
  intro j n x
  exact rescale (h.hN _) (leib_pos ht h.hD j) (h.keep_bound ht j _ n x)
    (keep_geom h.ha h.hB h.hC (h.center n) x) (keep_scale a B C A M j n)

theorem Prepared.discarded : Controlled (tail p u A M) a
    (fun j => (D j + leib T D j) * exp (H+ -A) * N (j-1)) := by
  refine ⟨h.ha.le, fun n => (h.reg n).sub ((h.kept ht).smooth n), ?_⟩
  intro j n x
  have hd := h.hD j
  have hl := leib_pos ht h.hD j
  by_cases hx : width M A n/4 ≤ |x-u n|
  · refine rescale (h.hN _) (add_nonneg hd hl) ?_
      (tail_geom h.ha h.hB h.hC (h.center n) hx) (tail_scale A M j n)
    unfold tail
    have hle : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤)
    rw [iteratedDeriv_sub ((h.reg n).of_le hle).contDiffAt
      (((h.kept ht).smooth n).of_le hle).contDiffAt, add_mul, add_mul]
    apply (norm_sub_le _ _).trans
    exact add_le_add (h.bound j _ n x) (h.keep_bound ht j _ n x)
  · have he : tail p u A M n =ᶠ[𝓝 x] (0 : ℝ → ℝ) := by
      filter_upwards [cut_one (width_one h.hA M n) (lt_of_not_ge hx)] with t he
      simp [tail, keep, he]
    rw [he.iteratedDeriv_eq j]
    have hn := h.hN (j-1)
    have hp := dp n
    have hz (m : ℕ) : iteratedDeriv m (0 : ℝ → ℝ) = 0 := by
      induction m with
      | zero => simp
      | succ m ih => rw [iteratedDeriv_succ, ih]; ext; simp
    simp only [hz, Pi.zero_apply, norm_zero, mul_zero]
    positivity
end PositiveInterpolation.Window
