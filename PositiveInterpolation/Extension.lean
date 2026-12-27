import PositiveInterpolation.Boundary
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension

noncomputable section
namespace PositiveInterpolation.Strip
open Set BoundedContinuousFunction

private structure Point (S : Set ℂ) where
  w : ℂ
  mem : w ∈ S

private instance (S) : TopologicalSpace (Point S) := ⊥
private instance (S) : DiscreteTopology (Point S) := ⟨rfl⟩

/-- Extend a contour integral without changing any continuous trace.
The algebraic retraction is used only to make the operator total. -/
theorem extendBoundary {S : Set ℂ} {P : ℝ} (hp : 0 ≤ P) (I : (ℂ → ℂ) → ℂ)
    (add : ∀ f g, ContinuousOn f S → ContinuousOn g S → I (f+g) = I f + I g)
    (mul : ∀ (c : ℂ) f, I (c • f) = c * I f)
    (est : ∀ f C, 0 ≤ C → (∀ w ∈ S, ‖f w‖ ≤ C) → ‖I f‖ ≤ P * C)
    (agree : ∀ f g, EqOn f g S → I f = I g) :
    ∃ L : Boundary S P, ∀ f, ContinuousOn f S → (∃ C, ∀ w ∈ S, ‖f w‖ ≤ C) → L.op f = I f := by
  classical
  let E := Point S →ᵇ ℂ
  let inc : E →ₗ[ℂ] (Point S → ℂ) :=
    ⟨⟨fun f => f, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨back,hback⟩ := inc.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (fun f g h => BoundedContinuousFunction.ext (congrFun h)))
  let res : (ℂ → ℂ) →ₗ[ℂ] (Point S → ℂ) :=
    ⟨⟨fun f x => f x.w, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let tr := back.comp res
  have ht (f : ℂ → ℂ) (C : ℝ) (hf : ∀ w ∈ S, ‖f w‖ ≤ C) (x : Point S) :
      tr f x = f x.w := by
    let g : E := mkOfBound ⟨res f,continuous_of_discreteTopology⟩ (C+C) (fun p q =>
      (dist_le_norm_add_norm _ _).trans (add_le_add (hf _ p.mem) (hf _ q.mem)))
    exact congrFun (congrArg inc (DFunLike.congr_fun hback g)) x
  let lift : E →ₗ[ℂ] (ℂ → ℂ) :=
    { toFun := fun f w => if h : w ∈ S then f ⟨w,h⟩ else 0
      map_add' := by intros; funext w; by_cases h : w ∈ S <;> simp [h]; rfl
      map_smul' := by intros; funext w; by_cases h : w ∈ S <;> simp [h]; rfl }
  have hl (f : E) (w : ℂ) (h : w ∈ S) : lift f w = f ⟨w,h⟩ := dif_pos h
  let V : Submodule ℂ E :=
    { carrier := {f | ContinuousOn (lift f) S}
      zero_mem' := by simp; exact continuousOn_const
      add_mem' := by
        intro f g hf hg
        change ContinuousOn (lift (f+g)) S
        rw [map_add]; exact ContinuousOn.add hf hg
      smul_mem' := by
        intro c f hf
        change ContinuousOn (lift (c • f)) S
        rw [map_smul]; exact (continuousOn_const (c := c)).smul hf }
  let A : V →ₗ[ℂ] ℂ :=
    { toFun := fun f => I (lift f.val)
      map_add' := by
        intro f g; simp only [Submodule.coe_add,map_add]; exact add _ _ f.prop g.prop
      map_smul' := by
        intro c f; simp only [Submodule.coe_smul_of_tower,map_smul]; exact mul _ _ }
  have hA (f : V) : ‖A f‖ ≤ P * ‖f‖ := by
    apply est _ _ (norm_nonneg _)
    intro w hw; rw [hl _ _ hw]; exact norm_coe_le_norm _ _
  obtain ⟨B,hB,hN⟩ := exists_extension_norm_eq V (A.mkContinuous P hA)
  refine ⟨⟨B.toLinearMap.comp tr,hp,?_⟩,?_⟩
  · intro f C hc hf
    exact (B.le_opNorm (tr f)).trans (mul_le_mul
      (hN.trans_le (A.mkContinuous_norm_le hp hA))
      ((BoundedContinuousFunction.norm_le hc).mpr fun x => by rw [ht f C hf]; exact hf _ x.mem)
      (norm_nonneg _) hp)
  · rintro f hf ⟨C,hC⟩
    have he : EqOn (lift (tr f)) f S := fun w hw => (hl _ w hw).trans (ht f C hC ⟨w,hw⟩)
    exact (hB ⟨tr f,hf.congr he⟩).trans (agree _ _ he)
end PositiveInterpolation.Strip
