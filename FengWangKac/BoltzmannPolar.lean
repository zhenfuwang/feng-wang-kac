import FengWangKac.BoltzmannDirection
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Disintegration of pair volume into center, relative speed and direction -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {V : Configuration n} {p : Pair} {z u : Velocity}
  {σ τ : Direction} {r s : ℝ}

def coordinates : Pair ≃ᵐ Pair where
  toFun p := (center p,relative p)
  invFun := Function.uncurry assemble
  left_inv := assemble_pair
  right_inv _ := Prod.ext (center_assemble _ _) (relative_assemble _ _)
  measurable_toFun := continuous_center.measurable.prodMk continuous_relative.measurable
  measurable_invFun := continuous_assemble.measurable

/-- A subtraction and a shear each have unit Jacobian. -/
theorem coordinates_preserving : MeasurePreserving coordinates volume volume := by
  let μ : Measure Velocity := volume
  have h₁ : MeasurePreserving (fun p : Pair => (p.1-p.2,p.2)) (μ.prod μ) (μ.prod μ) :=
    measurePreserving_sub_prod μ μ
  let shift (z w : Velocity) := (2:ℝ)⁻¹ • z + w
  have h₂ : MeasurePreserving (fun p : Pair => (p.1,shift p.1 p.2)) (μ.prod μ) (μ.prod μ) :=
    (MeasurePreserving.id μ).skew_product (g := shift)
      (by unfold Function.uncurry shift; fun_prop) (ae_of_all _ fun z => map_add_left_eq_self μ _)
  have he : (coordinates : Pair → Pair) =
      Prod.swap ∘ (fun p : Pair => (p.1,shift p.1 p.2)) ∘ (fun p : Pair => (p.1-p.2,p.2)) := by
    funext p
    refine Prod.ext ?_ rfl
    change center p = shift (p.1-p.2) p.2
    unfold center shift
    module
  rw [he]
  exact Measure.measurePreserving_swap.comp (h₂.comp h₁)

theorem assemble_preserving : MeasurePreserving (Function.uncurry assemble)
    (volume : Measure Pair) volume := coordinates_preserving.symm

theorem polar_preserving : MeasurePreserving
    (fun p : Direction × Radius => (p.2 : ℝ) • (p.1 : Velocity)) (surface.prod radial) volume := by
  let E := (homeomorphUnitSphereProd Velocity).toMeasurableEquiv
  let μ : Measure Velocity := volume
  have hp : MeasurePreserving E (μ.comap (↑)) (surface.prod radial) := by
    change MeasurePreserving (homeomorphUnitSphereProd Velocity) (μ.comap (↑))
      (surface.prod radial)
    simpa only [finrank_euclideanSpace_fin] using μ.measurePreserving_homeomorphUnitSphereProd
  have hc : MeasurePreserving ((↑) : ({(0:Velocity)}ᶜ : Set Velocity) → Velocity)
      (μ.comap (↑)) μ := by
    refine ⟨measurable_subtype_coe,?_⟩
    rw [map_comap_subtype_coe (measurableSet_singleton _).compl,restrict_compl_singleton]
  exact hc.comp hp.symm

abbrev Shell := Velocity × Radius
abbrev shells : Measure Shell := volume.prod radial

def atDirection (s : Shell) (σ : Direction) :=
  assemble s.1 ((s.2 : ℝ) • (σ : Velocity))

theorem shell_preserving : MeasurePreserving (Function.uncurry atDirection)
    (shells.prod surface) volume := by
  have h := polar_preserving.comp Measure.measurePreserving_swap
  exact assemble_preserving.comp (((MeasurePreserving.id (volume : Measure Velocity)).prod h).comp
    (measurePreserving_prodAssoc volume radial surface))

@[simp] theorem speed_atDirection (s : Shell) (σ : Direction) :
    speed (atDirection s σ) = (s.2 : ℝ) := by
  rw [speed,atDirection,relative_assemble,norm_smul,unit_norm,mul_one,
    Real.norm_of_nonneg s.2.property.le]

@[simp] theorem incoming_atDirection (s : Shell) (σ : Direction) :
    incoming (atDirection s σ) = σ := by
  apply Subtype.ext
  rw [incoming_eq (by rw [speed_atDirection]; exact s.2.property.ne'),speed_atDirection,
    atDirection,relative_assemble,inv_smul_smul₀ s.2.property.ne']

@[simp] theorem outgoing_atDirection (s : Shell) (σ τ : Direction) :
    outgoing (atDirection s σ) τ = atDirection s τ := by
  rw [outgoing,speed_atDirection,atDirection,center_assemble]
  rfl

theorem surface_mass : surface.real univ = 4 * π := by
  rw [surface,Measure.toSphere_real_apply_univ,finrank_euclideanSpace_fin,Measure.real,
    EuclideanSpace.volume_ball_fin_three]
  norm_num [ENNReal.toReal_ofReal (show 0 ≤ π * 4 / 3 by positivity)]
  ring

end FengWangKac.Boltzmann
