import FengWangKac.BoltzmannHSLwvAdmissible

/-! # One-particle smoothing and dual Fisher estimates -/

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

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

namespace Marginal
open LongTime KacFisherPropagation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

variable {Z : ∀ n, ℝ → State n} {φ ψ : ℕ → ℕ}
variable {U : ∀ k, ℝ → Configuration k → ℝ}

open Continuation.Viscosity Sums

variable {A₁ : ∀ k, Configuration k → ℝ}

open Appendix Fisher Fisher.LocalCap
variable {f₁ g₁ j₁ d₁ : Velocity → ℝ}

def single : Velocity ≃ᵐ Configuration 1 := (MeasurableEquiv.funUnique (Fin 1) Velocity).symm

theorem single_preserving : MeasurePreserving single :=
  (volume_preserving_funUnique (Fin 1) Velocity).symm _

theorem single_eq : ⇑single = ⇑(injectionAt (0:Fin 1)) := by
  funext v i
  rw [injection_eq,if_pos (Subsingleton.elim _ _)]
  rfl

theorem single_regular : ContDiff ℝ 2 single := by
  rw [single_eq]
  exact ContinuousLinearMap.contDiff _

theorem single_product (f : Velocity → ℝ) (v : Velocity) :
    tensorDensity f (single v) = f v := by
  rw [tensorDensity,Fin.prod_univ_one]
  rfl

theorem single_deriv {H : Configuration 1 → ℝ} (hd : Differentiable ℝ H)
    (v z : Velocity) :
    fderiv ℝ (H ∘ single) v z = ⟪particleGradient H 0 (single v),z⟫_ℝ := by
  rw [← injection_deriv (hd _),single_eq,fderiv_comp v (hd _) ((injectionAt _).differentiable _),
    ContinuousLinearMap.fderiv]
  rfl

theorem one_law (hf : Density f₁) (hI : 0 ≤ I)
    (hj : ParticleFisherBound (tensorDensity (N := 1) f₁) I) :
    FisherLaw (tensorDensity (N := 1) f₁) I :=
  ⟨tensorDensity_integrable hf.integrable,ae_of_all _ fun V =>
    tensorDensity_nonneg hf.nonneg V,tensorDensity_mass_one hf.mass,hI,hj⟩

def mollifyOne (m : ℕ) (f : Velocity → ℝ) : Velocity → ℝ :=
  particleMollify m (tensorDensity f) ∘ single

theorem mollifyOne_nonneg (hf : Density f₁) (m : ℕ) (v : Velocity) :
    0 ≤ mollifyOne m f₁ v :=
  mollify_nonneg (ae_of_all _ fun _ => tensorDensity_nonneg hf.nonneg _) _ _

theorem mollifyOne_mass (hf : Density f₁) (m : ℕ) :
    (∫ v, mollifyOne m f₁ v) = 1 :=
  (single_preserving.integral_comp' _).trans ((particleMollify_integral
    (tensorDensity_integrable hf.integrable) m).trans (tensorDensity_mass_one hf.mass))

theorem mollifyOne_int (hf : Density f₁) (m : ℕ) : Integrable (mollifyOne m f₁) :=
  single_preserving.integrable_comp_of_integrable
    (particleMollify_integrable (tensorDensity_integrable hf.integrable) _)

theorem mollifyOne_smooth (hf : Density f₁) (m : ℕ) : ContDiff ℝ 2 (mollifyOne m f₁) :=
  ((particleMollify_smooth (tensorDensity_integrable hf.integrable).locallyIntegrable m).of_le
    (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))).comp single_regular

theorem mollifyOne_gap (hf : Density f₁) (hI : 0 ≤ I)
    (hj : ParticleFisherBound (tensorDensity (N := 1) f₁) I) (m : ℕ) :
    velocityL1 (mollifyOne m f₁) f₁ ≤ scale m * I := by
  have h := (one_law hf hI hj).approximation m
  rw [← single_preserving.integral_comp'] at h
  simpa only [velocityL1,mollifyOne,Function.comp_apply,single_product,Nat.cast_one,one_mul] using h

theorem mollifyOne_budget (hf : Density f₁) (hI : 0 ≤ I)
    (hj : ParticleFisherBound (tensorDensity (N := 1) f₁) I) (m : ℕ) :
    ∃ J, Expected volume J (I^2) ∧ ∀ v z,
      2 * fderiv ℝ (mollifyOne m f₁) v z ≤ ‖z‖^2 * mollifyOne m f₁ v + J v := by
  have hl := one_law hf hI hj
  obtain ⟨B,hb,hs⟩ := hj.exists_weakScore hI hl.integrable hl.nonneg
  let G := fun W => ‖B W 0‖^2 * tensorDensity f₁ W
  refine ⟨particleMollify m G ∘ single,⟨single_preserving.integrable_comp_of_integrable
    (particleMollify_integrable (hs 0).1 m),?_⟩,fun v z => ?_⟩
  · exact (single_preserving.integral_comp' _).trans_le
      ((particleMollify_integral (hs 0).1 _).trans_le (hs 0).2)
  rw [mollifyOne,single_deriv
    ((particleMollify_smooth hl.integrable.locallyIntegrable m).differentiable (by simp)),
    real_inner_comm]
  exact mollify_test hl.integrable hl.nonneg hb 0 (hs 0).1 m _ _

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
