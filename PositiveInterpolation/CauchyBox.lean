import PositiveInterpolation.Normalize

noncomputable section
namespace PositiveInterpolation.Strip.Box
open Set Filter Topology

variable (b : Box) {z : ℂ} {F : ℂ → ℂ}

theorem vanish (hf : DifferentiableOn ℂ F b.body) : b.functional.op F = 0 := by
  rw [b.eval (hf.continuousOn.mono diff_subset),b.zero hf]

/-- Subtract the value at z before dividing. The remaining divided
difference is holomorphic across the whole closed rectangle. -/
theorem inside (hf : DifferentiableOn ℂ F b.body) (hz : z ∈ b.core) :
    cauchy b.normalized F z = F z := by
  have hs := (Complex.differentiableOn_dslope (mem_of_superset (b.opened.mem_nhds hz)
    b.sub)).mpr hf
  have e : b.functional.op (fun w => F w / (w-z)) =
      b.functional.op (dslope F z + F z • pole z) := by
    apply b.functional.eqOn
    intro w hw
    have hn := b.away hz w hw
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,pole,
      dslope_of_ne _ (sub_ne_zero.mp hn),slope_def_field]
    field_simp
    ring
  have hn := norm_pos_iff.mp (b.floor_pos.trans_le b.index_lower)
  change (b.index b.center)⁻¹ * b.functional.op (fun w => F w / (w-z)) = F z
  rw [e,map_add,map_smul,b.vanish hs,zero_add,smul_eq_mul]
  change _ * (F z * b.index z) = _
  rw [b.index_const hz]
  field_simp

theorem outside (hf : DifferentiableOn ℂ F b.body) (hz : z ∉ b.body) :
    cauchy b.normalized F z = 0 := by
  have h : DifferentiableOn ℂ (fun w => F w / (w-z)) b.body :=
    hf.div (differentiableOn_id.sub (differentiableOn_const z))
      (fun w hw => sub_ne_zero.mpr fun e => hz (e ▸ hw))
  change (b.index b.center)⁻¹ * b.functional.op (fun w => F w / (w-z)) = 0
  rw [b.vanish h,mul_zero]

theorem inside_near (hf : DifferentiableOn ℂ F b.body) (hz : z ∈ b.core) :
    cauchy b.normalized F =ᶠ[𝓝 z] F := by
  filter_upwards [b.opened.mem_nhds hz] with w hw
  exact b.inside hf hw

theorem outside_near (hf : DifferentiableOn ℂ F b.body) (hz : z ∉ b.body) :
    cauchy b.normalized F =ᶠ[𝓝 z] 0 := by
  filter_upwards [b.closed.isOpen_compl.mem_nhds hz] with w hw
  exact b.outside hf hw

end PositiveInterpolation.Strip.Box
