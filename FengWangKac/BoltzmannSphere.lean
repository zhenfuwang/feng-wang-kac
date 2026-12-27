import FengWangKac.BoltzmannPolar
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Orthogonal invariance of angular integration -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {V : Configuration n} {p : Pair} {z u : Velocity}
  {σ τ : Direction} {r s : ℝ}

open scoped Pointwise ENNReal

abbrev Orthogonal := Velocity ≃ₗᵢ[ℝ] Velocity

def turn (R : Orthogonal) : Direction ≃ᵐ Direction where
  toFun σ := ⟨R σ,by rw [Metric.mem_sphere,dist_zero_right,R.norm_map,unit_norm]⟩
  invFun σ := ⟨R.symm σ,by rw [Metric.mem_sphere,dist_zero_right,R.symm.norm_map,unit_norm]⟩
  left_inv σ := Subtype.ext (R.symm_apply_apply _)
  right_inv σ := Subtype.ext (R.apply_symm_apply _)
  measurable_toFun := (R.continuous.measurable.comp measurable_subtype_coe).subtype_mk
  measurable_invFun := (R.symm.continuous.measurable.comp measurable_subtype_coe).subtype_mk

theorem turn_preserving (R : Orthogonal) : MeasurePreserving (turn R) surface surface := by
  refine ⟨(turn R).measurable,?_⟩
  ext s hs
  rw [Measure.map_apply (turn R).measurable hs,surface,
    Measure.toSphere_apply' _ ((turn R).measurable hs),Measure.toSphere_apply' _ hs]
  have he : Ioo (0:ℝ) 1 • ((↑) '' ((turn R) ⁻¹' s) : Set Velocity) =
      R ⁻¹' (Ioo (0:ℝ) 1 • ((↑) '' s : Set Velocity)) := by
    ext v
    constructor
    · rintro ⟨a,ha,w,⟨σ,hσ,rfl⟩,rfl⟩
      exact ⟨a,ha,_,⟨turn R σ,hσ,rfl⟩,(map_smul R a (σ:Velocity)).symm⟩
    rintro ⟨a,ha,w,⟨σ,hσ,rfl⟩,hv⟩
    refine ⟨a,ha,_,⟨(turn R).symm σ,?_,rfl⟩,?_⟩
    · simpa using hσ
    apply R.injective
    rw [map_smul]
    change a • R (R.symm σ) = _
    rwa [R.apply_symm_apply]
  rw [he,R.measurePreserving.measure_preimage_emb R.toHomeomorph.measurableEmbedding]

theorem antipodal : MeasurePreserving (fun σ : Direction => -σ) surface surface :=
  turn_preserving (LinearIsometryEquiv.neg ℝ)

theorem move_axis (σ τ : Direction) : ∃ R : Orthogonal, R (σ : Velocity) = τ :=
  ⟨_,Submodule.reflection_sub ((unit_norm σ).trans (unit_norm τ).symm)⟩

def dot (σ τ : Direction) := ⟪(σ : Velocity),(τ : Velocity)⟫_ℝ

theorem angular_integral (b : ℝ → ℝ) (σ τ : Direction) :
    (∫ ζ, b (dot σ ζ) ∂surface) = ∫ ζ, b (dot τ ζ) ∂surface := by
  obtain ⟨R,hR⟩ := move_axis σ τ
  rw [← (turn_preserving R).integral_comp' (fun ζ => b (dot τ ζ))]
  have hh (ζ) : dot τ (turn R ζ) = dot σ ζ := by
    change ⟪(τ : Velocity),R ζ⟫_ℝ = _
    rw [← hR,R.inner_map_map]
    rfl
  simp only [hh]

theorem angular_lintegral (b : ℝ → ℝ≥0∞) (σ τ : Direction) :
    (∫⁻ ζ, b (dot σ ζ) ∂surface) = ∫⁻ ζ, b (dot τ ζ) ∂surface := by
  obtain ⟨R,hR⟩ := move_axis σ τ
  rw [← (turn_preserving R).lintegral_comp_emb (turn R).measurableEmbedding
    (fun ζ => b (dot τ ζ))]
  have hh (ζ) : dot τ (turn R ζ) = dot σ ζ := by
    change ⟪(τ : Velocity),R ζ⟫_ℝ = _
    rw [← hR,R.inner_map_map]
    rfl
  simp only [hh]

end FengWangKac.Boltzmann
