import FengWangKac.BoltzmannCoreCrossingMorrey
import FengWangKac.BoltzmannFreeDataChaos

/-! # A localized shortfall from a positive lower bound and stability under L1 perturbations -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialFloor
open Fisher.LocalCap
open Sharp.Rosenthal Spread Decay Partial Appendix.Regularized

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}

variable {X₁ ν₁ Y₁ D₁ : ℝ}
namespace Seed
open Relaxation

def deficit (f : Velocity → ℝ) (y : Velocity) (r m : ℝ) :=
  (closedBall y (3*r)).indicator (fun v => max (2*m-f v) 0)

theorem deficit_nn (f : Velocity → ℝ) (y v : Velocity) (r m : ℝ) :
    0 ≤ deficit f y r m v := indicator_nonneg (fun _ _ => le_max_right _ _) _

theorem deficit_meas (hf : Density f) (y : Velocity) (r m : ℝ) :
    Measurable (deficit f y r m) :=
  (((measurable_const.sub hf.measurable).max measurable_const).indicator measurableSet_closedBall)

theorem deficit_int (hf : Density f) (y : Velocity) (r m : ℝ) :
    Integrable (deficit f y r m) := by
  have hi : IntegrableOn (fun _ => 2*m) (closedBall y (3*r)) :=
    integrableOn_const measure_closedBall_lt_top.ne
  have hj : IntegrableOn (fun _ => (0:ℝ)) (closedBall y (3*r)) :=
    integrableOn_const measure_closedBall_lt_top.ne
  apply (integrable_indicator_iff measurableSet_closedBall).mpr
  exact (hi.sub hf.integrable.integrableOn).sup hj

theorem transfer (hf : Density f) (hg : Density g) (y : Velocity) (r m : ℝ) :
    (∫ v, deficit f y r m v) ≤ (∫ v, deficit g y r m v) + velocityL1 f g := by
  unfold velocityL1
  have hi := deficit_int hg y r m
  have he := (hf.integrable.sub' hg.integrable).abs
  rw [← integral_add hi he]
  refine integral_mono (deficit_int hf y r m) (hi.add he) (fun v => ?_)
  change deficit f y r m v ≤ deficit g y r m v + |f v - g v|
  unfold deficit
  by_cases hv : v ∈ closedBall y (3*r)
  · rw [indicator_of_mem hv,indicator_of_mem hv]
    refine max_le ?_ (add_nonneg (le_max_right _ _) (abs_nonneg _))
    linarith only [neg_le_abs (f v-g v),le_max_left (2*m-g v) 0]
  rw [indicator_of_notMem hv,indicator_of_notMem hv,zero_add]
  exact abs_nonneg _

end Seed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
