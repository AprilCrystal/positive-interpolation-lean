import PositiveInterpolation.Extension
import PositiveInterpolation.Cluster

noncomputable section
namespace PositiveInterpolation.Strip
open Set MeasureTheory Topology

/-- Rectangles of Lemma 6.8, with half-width d and height in [1/2,2]. -/
structure Box where
  d : ℝ
  lo : ℝ
  hi : ℝ
  pos : 0 < d
  lower : 1/2 ≤ hi-lo
  upper : hi-lo ≤ 2

namespace Box
variable (b : Box)
def body := Icc (-b.d) b.d ×ℂ Icc b.lo b.hi
def core := Ioo (-b.d) b.d ×ℂ Ioo b.lo b.hi
def rim := b.body \ b.core
def center := line 0 ((b.lo+b.hi)/2)

theorem wide : -b.d ≤ b.d := neg_le_self b.pos.le
theorem tall : b.lo ≤ b.hi := by linarith [b.lower]
theorem closed : IsClosed b.body := isClosed_Icc.reProdIm isClosed_Icc
theorem opened : IsOpen b.core := isOpen_Ioo.reProdIm isOpen_Ioo
theorem compact : IsCompact b.rim :=
  (isCompact_Icc.reProdIm isCompact_Icc).diff b.opened
theorem mid : b.center ∈ b.core := by
  simp [center,core,Complex.mem_reProdIm]; refine ⟨b.pos,?_,?_⟩ <;> linarith [b.pos,b.lower]

theorem sub : b.core ⊆ b.body := by
  intro z hz
  exact Complex.mem_reProdIm.mpr ⟨Ioo_subset_Icc_self (Complex.mem_reProdIm.mp hz).1,
    Ioo_subset_Icc_self (Complex.mem_reProdIm.mp hz).2⟩

theorem convex : Convex ℝ b.core := by
  intro x hx y hy r s hr hs he
  simp only [core,Complex.mem_reProdIm,Complex.add_re,Complex.add_im,
    Complex.smul_re,Complex.smul_im] at *
  exact ⟨convex_Ioo _ _ hx.1 hy.1 hr hs he,convex_Ioo _ _ hx.2 hy.2 hr hs he⟩

def H (y x : ℝ) := line x y
def V (x y : ℝ) := line x y

theorem hor {y : ℝ} (hy : y = b.lo ∨ y = b.hi) :
    MapsTo (H y) (uIcc (-b.d) b.d) b.rim := by
  rw [uIcc_of_le b.wide]
  intro x hx
  rcases hy with rfl|rfl <;>
    simp [rim,body,core,H,Complex.mem_reProdIm,hx,b.tall]

theorem ver {x : ℝ} (hx : x = b.d ∨ x = -b.d) :
    MapsTo (V x) (uIcc b.lo b.hi) b.rim := by
  rw [uIcc_of_le b.tall]
  intro y hy
  rcases hx with rfl|rfl <;>
    simp [rim,body,core,V,Complex.mem_reProdIm,hy,b.wide]

variable {b} {f g : ℂ → ℂ}
theorem intH (hf : ContinuousOn f b.rim) {y} (hy : y = b.lo ∨ y = b.hi) :
    IntervalIntegrable (fun x => f (H y x)) volume (-b.d) b.d :=
  (hf.comp (show Continuous (H y) by unfold H line; fun_prop).continuousOn (b.hor hy)).intervalIntegrable

theorem intV (hf : ContinuousOn f b.rim) {x} (hx : x = b.d ∨ x = -b.d) :
    IntervalIntegrable (fun y => f (V x y)) volume b.lo b.hi :=
  (hf.comp (show Continuous (V x) by unfold V line; fun_prop).continuousOn (b.ver hx)).intervalIntegrable

variable (b)
def raw (f : ℂ → ℂ) :=
  (∫ x in -b.d..b.d, f (H b.lo x)) - (∫ x in -b.d..b.d, f (H b.hi x)) +
  Complex.I * (∫ y in b.lo..b.hi, f (V b.d y)) -
  Complex.I * (∫ y in b.lo..b.hi, f (V (-b.d) y))

theorem zero (hf : DifferentiableOn ℂ f b.body) : b.raw f = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    (line (-b.d) b.lo) (line b.d b.hi)
  simp only [re_line,im_line,uIcc_of_le b.wide,uIcc_of_le b.tall,smul_eq_mul] at h
  exact h hf

def perim (d : ℝ) := 4*d+4
theorem estimate (f : ℂ → ℂ) (C : ℝ) (hc : 0 ≤ C) (hf : ∀ w ∈ b.rim, ‖f w‖ ≤ C) :
    ‖b.raw f‖ ≤ perim b.d * C := by
  have horB (y) (hy : y = b.lo ∨ y = b.hi) :
      ‖∫ x in -b.d..b.d, f (H y x)‖ ≤ C * |b.d - -b.d| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x hx =>
      hf _ (b.hor hy (uIoc_subset_uIcc hx))
  have verB (x) (hx : x = b.d ∨ x = -b.d) :
      ‖∫ y in b.lo..b.hi, f (V x y)‖ ≤ C * |b.hi-b.lo| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun y hy =>
      hf _ (b.ver hx (uIoc_subset_uIcc hy))
  unfold raw perim
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  apply (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl).trans
  simp only [norm_mul,Complex.norm_I,one_mul]
  apply (add_le_add (add_le_add (add_le_add (horB _ (.inl rfl)) (horB _ (.inr rfl)))
    (verB _ (.inl rfl))) (verB _ (.inr rfl))).trans
  rw [abs_of_nonneg (sub_nonneg.mpr b.wide),abs_of_nonneg (sub_nonneg.mpr b.tall)]
  nlinarith [b.upper]

theorem exists_raw :
    ∃ L : Boundary b.rim (perim b.d), ∀ f, ContinuousOn f b.rim → L.op f = b.raw f := by
  have hp : 0 ≤ perim b.d := by unfold perim; linarith [b.pos]
  suffices ∃ L : Boundary b.rim (perim b.d), ∀ f, ContinuousOn f b.rim →
      (∃ C, ∀ w ∈ b.rim, ‖f w‖ ≤ C) → L.op f = b.raw f by
    obtain ⟨L,h⟩ := this
    exact ⟨L,fun f hf => h f hf (b.compact.exists_bound_of_continuousOn hf)⟩
  apply extendBoundary hp b.raw _ _ b.estimate
  · intro f g h
    unfold raw
    have eqH (y) (hy : y = b.lo ∨ y = b.hi) :=
      intervalIntegral.integral_congr (μ := volume) (f := f ∘ H y) (g := g ∘ H y)
        (fun _ hx => h (b.hor hy hx))
    have eqV (x) (hx : x = b.d ∨ x = -b.d) :=
      intervalIntegral.integral_congr (μ := volume) (f := f ∘ V x) (g := g ∘ V x)
        (fun _ hy => h (b.ver hx hy))
    simp only [Function.comp_def] at eqH eqV
    rw [eqH _ (.inl rfl),eqH _ (.inr rfl),eqV _ (.inl rfl),eqV _ (.inr rfl)]
  · intro f g hf hg
    simp only [raw,Pi.add_apply]
    rw [intervalIntegral.integral_add (intH hf (.inl rfl)) (intH hg (.inl rfl)),
      intervalIntegral.integral_add (intH hf (.inr rfl)) (intH hg (.inr rfl)),
      intervalIntegral.integral_add (intV hf (.inl rfl)) (intV hg (.inl rfl)),
      intervalIntegral.integral_add (intV hf (.inr rfl)) (intV hg (.inr rfl))]
    ring
  · intro c f
    simp only [raw,Pi.smul_apply,smul_eq_mul,intervalIntegral.integral_const_mul]
    ring

def functional := b.exists_raw.choose
theorem eval (hf : ContinuousOn f b.rim) : b.functional.op f = b.raw f :=
  b.exists_raw.choose_spec f hf

end Box
end PositiveInterpolation.Strip
