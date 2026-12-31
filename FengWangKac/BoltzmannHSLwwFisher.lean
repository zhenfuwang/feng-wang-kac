import FengWangKac.BoltzmannHSLwwSection

/-! # Disintegration of exchangeable Fisher information along one label -/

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

variable {f₁ g₁ j₁ d₁ : Velocity → ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {R₁ : Ω → Velocity → ℝ} {S₁ : ℕ → Ω → Velocity → ℝ}
variable {J₁ : Ω → ℝ} {J₂ : ℕ → Ω → ℝ}

variable {F₁ G₁ : Configuration (k+1) → ℝ}

theorem FisherLaw.smooth_sections (hf : FisherLaw F₁ I) (m : ℕ) :
    MeanCost volume (row (particleMollify m F₁)) (I^2) := by
  obtain ⟨B,hb,hs⟩ := hf.fisher.exists_weakScore hf.level hf.integrable hf.nonneg
  let G := fun W => ‖B W 0‖^2 * F₁ W
  have hi : Integrable G := (hs 0).1
  have hp : ∀ᵐ V ∂volume, 0 ≤ G V :=
    hf.nonneg.mono fun _ h => mul_nonneg (sq_nonneg _) h
  exact Marginal.smooth_sections
    ((particleMollify_smooth hf.integrable.locallyIntegrable m).of_le (by simp))
    (particleMollify_smooth hi.locallyIntegrable m).continuous.measurable
    ⟨particleMollify_integrable hi m,(particleMollify_integral hi _).trans_le (hs 0).2⟩
    (mollify_nonneg hp m) (mollify_test hf.integrable hf.nonneg hb 0 hi m)

/-- Disintegration before normalizing by the marginal density. -/
theorem FisherLaw.sections (hf : FisherLaw F₁ I) : MeanCost volume (row F₁) (I^2) := by
  refine MeanCost.closed (fun m => row_int (particleMollify_integrable hf.integrable m))
    (row_int hf.integrable) ?_ hf.smooth_sections
  have hs : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht := hs.mul_const (((k+1 : ℕ):ℝ) * I)
  rw [zero_mul] at ht
  refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun m => ?_) ht
  exact ((separateFirst_preserving k).integral_comp'
    (fun V => |particleMollify m F₁ V - F₁ V|)).trans_le (hf.approximation m)

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
