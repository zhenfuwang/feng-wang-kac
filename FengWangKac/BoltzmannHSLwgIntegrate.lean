import FengWangKac.BoltzmannHSLwgDecompose

/-! # Integrating shell inequalities over spectators, centers, and speeds -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

open Fisher
variable {x₀ y₀ u₁ u₂ : SphereFunction} {α : ℝ} {z₀ : Directions}

variable {Ψ : Velocity → ℝ} {X₀ Y₀ : Fin 3 → SphereFunction}

variable {B : Configuration n} {ρ : ℝ} {k : Fin 3}

variable {Y : Displacement n}

local instance shellSF : SFinite shells := by
  unfold shells radial
  infer_instance

local instance shellDF : SFinite (shells.prod surface) :=
  Measure.prod.instSFinite

local instance shellOF : SFinite ((volume : Measure (Others i j)).prod shells) :=
  Measure.prod.instSFinite

def assembleState (hij : i ≠ j) (z : (Others i j × Shell) × Direction) : Configuration n :=
  (separate hij).symm (atDirection z.1.2 z.2,z.1.1)

theorem assemble_preserves (hij : i ≠ j) :
    MeasurePreserving (assembleState hij)
      (((volume : Measure (Others i j)).prod shells).prod surface) volume := by
  have hs := (MeasurePreserving.id (volume : Measure (Others i j))).prod shell_preserving
  exact (separate_preserving hij).symm.comp (Measure.measurePreserving_swap.comp
    (hs.comp (measurePreserving_prodAssoc volume shells surface)))

theorem assemble_eq (hij : i ≠ j) (z : Others i j × Shell) (e : Direction) :
    assembleState hij (z,e) =
      location i j ((separate hij).symm (0,z.1)) z.2.1 (z.2.2:ℝ) e := by
  apply (separate hij).injective
  rw [assembleState,location,point,(separate hij).apply_symm_apply,
    separate_replace hij,(separate hij).apply_symm_apply]
  rfl

theorem shell_integrals (hij : i ≠ j) (hf : Integrable F) :
    Integrable (fun z : Others i j × Shell => ∫ e, F (assembleState hij (z,e)) ∂surface)
      (volume.prod shells) ∧
    (∫ V, F V) = ∫ z, ∫ e, F (assembleState hij (z,e)) ∂surface ∂(volume.prod shells) := by
  have hm := assemble_preserves hij
  have hi := hm.integrable_comp_of_integrable hf
  refine ⟨hi.integral_prod_left,?_⟩
  have ha : AEStronglyMeasurable F (Measure.map (assembleState hij)
      (((volume : Measure (Others i j)).prod shells).prod surface)) := by
    rw [hm.map_eq]
    exact hf.aestronglyMeasurable
  have he := integral_map hm.measurable.aemeasurable ha
  rw [hm.map_eq] at he
  exact he.trans (integral_prod _ hi)

theorem shell_mono (hij : i ≠ j) (hf : Integrable F) (hg : Integrable G)
    (hm : ∀ (V : Configuration n) (u : Velocity) (r : ℝ), 0 < r →
      (∫ e : Direction, G (location i j V u r e) ∂surface) ≤
      ∫ e : Direction, F (location i j V u r e) ∂surface) :
    (∫ V, G V) ≤ ∫ V, F V := by
  rw [(shell_integrals hij hg).2,(shell_integrals hij hf).2]
  refine integral_mono (shell_integrals hij hg).1 (shell_integrals hij hf).1 fun z => ?_
  simp_rw [assemble_eq hij]
  exact hm _ _ _ z.2.2.property

end ParticleFI
end FengWangKac.Boltzmann
