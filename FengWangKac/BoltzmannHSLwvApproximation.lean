import FengWangKac.BoltzmannHSLwvNorm

/-! # Approximation of arbitrary one-label Fisher laws by regular Boltzmann data -/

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

theorem normalized_budget (hf : Density f₁) (hI : 0 ≤ I)
    (hj : ParticleFisherBound (tensorDensity (N := 1) f₁) I) (m : ℕ)
    (hK : ∀ v z, ‖fderiv ℝ (crop m) v z‖ ≤ K * ‖z‖) :
    Fisher.information (normalizeOne m f₁) ≤
      (weightMass m f₁)⁻¹ * (2*I^2 + 8*K^2 + Fisher.information (thermal 1 0)) := by
  obtain ⟨J,he,hy⟩ := floored_budget hf hI hj m hK
  obtain ⟨_,_,hs⟩ := normalized_datum hf m
  have hi := inv_nonneg.mpr (weightMass_pos hf m).le
  refine fisher_from_dual hs.slice (he.scale hi) ?_
  intro v z
  have hd := (((floored_smooth hf m).differentiable (by norm_num) v).hasFDerivAt.const_mul
    (weightMass m f₁)⁻¹).fderiv
  unfold normalizeOne
  rw [hd,ContinuousLinearMap.smul_apply,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (hy v z) hi]

/-- The constant is independent of the density, its energy and its per-label
Fisher bound. The convergence and information estimates are simultaneous. -/
theorem smooth_law :
    ∃ C₀ > (0:ℝ), ∀ f J, Density f → 0 ≤ J →
      ParticleFisherBound (tensorDensity (N := 1) f) J →
      ∃ g : ℕ → Velocity → ℝ,
        Tendsto (fun m => velocityL1 (g m) f) atTop (𝓝 0) ∧
        ∀ m, ∃ c C a A L, LogSlice (g m) c C a A L ∧
          Fisher.information (g m) ≤ C₀ * (1+J^2) := by
  obtain ⟨K,_,hK⟩ := crop_derivative
  let D := Fisher.information (thermal 1 0)
  have hD : 0 ≤ D := by
    unfold D
    rw [← fisherAt_integral thermal_input.slice]
    exact integral_nonneg (fisherAt_pos thermal_input.density)
  refine ⟨2*(2+8*K^2+D),by positivity,fun f J hf hJ hj => ?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((mass_tendsto hf).eventually
    (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)))
  refine ⟨fun m => normalizeOne (m+N) f,(normalized_limit hf).comp (tendsto_add_atTop_nat N),
    fun m => ?_⟩
  obtain ⟨_,_,hd⟩ := normalized_datum hf (m+N)
  refine ⟨_,_,_,_,_,hd.slice,(normalized_budget hf hJ hj (m+N) (hK _)).trans ?_⟩
  have hh : (weightMass (m+N) f)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (weightMass_pos hf _)]
    linarith [hN (m+N) (Nat.le_add_left _ _)]
  refine (mul_le_mul_of_nonneg_right hh (show 0 ≤ 2*J^2 + 8*K^2 + D by positivity)).trans ?_
  linarith only [mul_nonneg (show 0 ≤ 8*K^2+D by positivity) (sq_nonneg J)]

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
