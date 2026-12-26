import FengWangKac.ScoreReference
import FengWangKac.ParticleCalculus

/-!
# The distributional Fisher bound and its test space

Use compactly supported C¹ velocity fields on configuration space,
testing one particle coordinate at a time. Integration against the
density defines a linear functional on this space.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace

namespace FengWangKac

variable {N : ℕ} {F : Configuration N → ℝ}

/-- A common L² bound for the distributional derivatives of the density. -/
def ParticleFisherBound (F : Configuration N → ℝ) (I : ℝ) : Prop :=
  ∀ (i : Fin N) (X : Configuration N → Velocity), ContDiff ℝ 1 X → HasCompactSupport X →
    |∫ V, particleDivergence X i V * F V| ≤ I * √(∫ V, ‖X V‖ ^ 2 * F V)

/-- Finite Fisher information expressed without choosing a score. -/
def FiniteParticleFisher (F : Configuration N → ℝ) : Prop :=
  ∃ I ≥ (0 : ℝ), ParticleFisherBound F I

namespace ParticleFisher

def testSpace (N : ℕ) : Submodule ℝ (Configuration N → Velocity) where
  carrier := {X | ContDiff ℝ 1 X ∧ HasCompactSupport X}
  zero_mem' := ⟨contDiff_const,by simp [HasCompactSupport,tsupport,Function.support]⟩
  add_mem' := fun hx hy => ⟨hx.1.add hy.1,hx.2.add hy.2⟩
  smul_mem' := fun c _ hx => ⟨contDiff_const.smul hx.1,
    hx.2.comp_left (g := fun x => c • x) (smul_zero _)⟩

theorem regular (X : testSpace N) : ContDiff ℝ 1 (X : Configuration N → Velocity) :=
  X.property.1

theorem compact (X : testSpace N) : HasCompactSupport (X : Configuration N → Velocity) :=
  X.property.2

private theorem component (X : testSpace N) (k : Fin 3) :
    Differentiable ℝ (fun V => X.val V k) :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).differentiable.comp ((regular X).differentiable le_rfl)

private theorem compact_component {X : Configuration N → Velocity} (hx : HasCompactSupport X)
    (k : Fin 3) : HasCompactSupport (fun V => X V k) :=
  hx.comp_left (g := EuclideanSpace.proj (𝕜 := ℝ) k) (map_zero _)

private theorem compact_divergence (X : testSpace N) (i : Fin N) :
    HasCompactSupport (particleDivergence X.val i) := by
  have h (k : Fin 3) :
      HasCompactSupport (fun V => particleGradient (fun W => X.val W k) i V k) :=
    compact_component (compact_particleGradient (component X k) (compact_component (compact X) k) i) k
  unfold particleDivergence
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

theorem divergence_int (hi : Integrable F) (X : testSpace N) (i : Fin N) :
    Integrable (fun V => particleDivergence X.val i V * F V) := by
  have hc := continuous_particleDivergence (regular X) i
  exact hi.bdd_mul hc.aestronglyMeasurable ((compact_divergence X i).exists_bound_of_continuous hc)

private theorem divergence_add (X Y : testSpace N) (i : Fin N) (V : Configuration N) :
    particleDivergence (X + Y).val i V =
      particleDivergence X.val i V + particleDivergence Y.val i V := by
  simp only [particleDivergence,← sum_add_distrib,Submodule.coe_add,Pi.add_apply,PiLp.add_apply]
  apply sum_congr rfl
  intro k _
  have hx := component X k V
  have hy := component Y k V
  rw [particleGradient_apply (hx.fun_add hy),particleGradient_apply hx,
    particleGradient_apply hy,fderiv_fun_add hx hy,ContinuousLinearMap.add_apply]

private theorem divergence_smul (c : ℝ) (X : testSpace N) (i : Fin N) (V : Configuration N) :
    particleDivergence (c • X).val i V = c * particleDivergence X.val i V := by
  have he := particleDivergence_smul (differentiableAt_const c)
    ((regular X).differentiable le_rfl V) i
  simpa only [particleGradient_eq (differentiableAt_const c),fderiv_const_apply,
    ContinuousLinearMap.zero_comp,map_zero,inner_zero_left,add_zero] using he

/-- Negative divergence pairing, with the sign chosen for the score identity. -/
def functional (hi : Integrable F) (i : Fin N) : testSpace N →ₗ[ℝ] ℝ where
  toFun X := -(∫ V, particleDivergence X.val i V * F V)
  map_add' X Y := by
    simp only [divergence_add,add_mul,integral_add (divergence_int hi X i)
      (divergence_int hi Y i),neg_add]
  map_smul' c X := by
    simp only [divergence_smul,mul_assoc,integral_const_mul,RingHom.id_apply,smul_eq_mul,mul_neg]

end ParticleFisher
end FengWangKac
