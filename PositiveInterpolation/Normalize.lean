import PositiveInterpolation.Winding

noncomputable section
namespace PositiveInterpolation.Strip.Box
open Set MeasureTheory

private theorem project {a b c : ℝ} (hab : a ≤ b) (L : ℂ →L[ℝ] ℝ)
    {f : ℝ → ℂ} (hf : ContinuousOn f (uIcc a b)) (h : ∀ x ∈ Icc a b, c ≤ L (f x)) :
    (b-a)*c ≤ L (∫ x in a..b, f x) := by
  rw [← L.intervalIntegral_comp_comm (hf.intervalIntegrable)]
  have he := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (μ := volume) (c := c))
    ((L.continuous.comp_continuousOn hf).intervalIntegrable) h
  simpa only [intervalIntegral.integral_const,smul_eq_mul,Function.comp_def] using he

def floorBound (d : ℝ) := (1/2) * (d/(d*d+4))
def cost (d : ℝ) := perim d / floorBound d

variable (b : Box)
theorem floor_pos : 0 < floorBound b.d := by
  have := b.pos; unfold floorBound; positivity

/-- All four contributions to the imaginary part have the same sign.
Only the right edge is needed for a quantitative lower bound. -/
theorem index_lower : floorBound b.d ≤ ‖b.index b.center‖ := by
  have h := b.pole_cont (z := b.center) (fun e => e.2 b.mid)
  have hh (y) (hy : y = b.lo ∨ y = b.hi) :
      ContinuousOn (fun x => pole b.center (H y x)) (uIcc (-b.d) b.d) :=
    h.comp (show Continuous (H y) by unfold H line; fun_prop).continuousOn (b.hor hy)
  have hv (x) (hx : x = b.d ∨ x = -b.d) :
      ContinuousOn (fun y => pole b.center (V x y)) (uIcc b.lo b.hi) :=
    h.comp (show Continuous (V x) by unfold V line; fun_prop).continuousOn (b.ver hx)
  have bot := project b.wide Complex.imCLM (hh _ (.inl rfl)) (c := 0) (by
    intro x _
    rw [Complex.imCLM_apply,pole,Complex.inv_im]
    apply div_nonneg _ (Complex.normSq_nonneg _)
    simp only [Complex.sub_im,H,center,im_line]; linarith [b.tall])
  have top := project b.wide (-Complex.imCLM) (hh _ (.inr rfl)) (c := 0) (by
    intro x _
    rw [ContinuousLinearMap.neg_apply,Complex.imCLM_apply,pole,Complex.inv_im,← neg_div,neg_neg]
    apply div_nonneg _ (Complex.normSq_nonneg _)
    simp only [Complex.sub_im,H,center,im_line]; linarith [b.tall])
  have left := project b.tall (-Complex.reCLM) (hv _ (.inr rfl)) (c := 0) (by
    intro y _
    rw [ContinuousLinearMap.neg_apply,Complex.reCLM_apply,pole,Complex.inv_re,← neg_div]
    apply div_nonneg _ (Complex.normSq_nonneg _)
    simp [V,center,b.pos.le])
  have right := project b.tall Complex.reCLM (hv _ (.inl rfl)) (c := b.d/(b.d*b.d+4)) (by
    intro y hy
    rw [Complex.reCLM_apply,pole,Complex.inv_re]
    have hn := Complex.normSq_pos.mpr (b.away b.mid _ (b.ver (.inl rfl)
      (show y ∈ uIcc b.lo b.hi by rwa [uIcc_of_le b.tall])))
    rw [show (V b.d y - b.center).re = b.d by simp [V,center]]
    apply div_le_div_of_nonneg_left b.pos.le hn
    simp only [Complex.normSq_apply,Complex.sub_im,Complex.sub_re,V,center,re_line,im_line,sub_zero]
    have h1 : -2 ≤ y - (b.lo+b.hi)/2 := by linarith [hy.1,b.upper]
    have h2 : y - (b.lo+b.hi)/2 ≤ 2 := by linarith [hy.2,b.upper]
    nlinarith)
  have hd := b.pos
  have low := mul_le_mul_of_nonneg_right b.lower (by positivity : 0 ≤ b.d/(b.d*b.d+4))
  apply le_trans _ (Complex.im_le_norm _)
  rw [index,b.eval h,raw,Complex.sub_im,Complex.add_im,Complex.sub_im,Complex.I_mul_im,Complex.I_mul_im]
  simp only [ContinuousLinearMap.neg_apply,Complex.imCLM_apply,Complex.reCLM_apply,mul_zero]
    at bot top left right
  unfold floorBound
  linarith only [bot,top,left,right,low]

def normalized : Boundary b.rim (cost b.d) where
  op := (b.index b.center)⁻¹ • b.functional.op
  pos := div_nonneg b.functional.pos b.floor_pos.le
  est := by
    intro f C hc hf
    change ‖(b.index b.center)⁻¹ * b.functional.op f‖ ≤ _
    rw [norm_mul,norm_inv, cost, div_eq_inv_mul,mul_assoc]
    apply mul_le_mul _ (b.functional.est f C hc hf) (norm_nonneg _) (by have := b.floor_pos; positivity)
    simpa only [one_div] using one_div_le_one_div_of_le b.floor_pos b.index_lower

end PositiveInterpolation.Strip.Box
