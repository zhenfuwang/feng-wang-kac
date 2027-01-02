import FengWangKac.BoltzmannEntropyTimeSeedSelect
import FengWangKac.BoltzmannSeedFloorGaussian

/-! # Quadratic mass growth on peak and fourth moment windows -/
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
namespace EntropySeed
open Relaxation EntropyCompact Comparison
open Appendix.ClassicalUpgrade Fluctuation
open scoped ComplexConjugate
variable {μ ρ' μ' : Measure Velocity} {ζ ξ' ξ₁ : Velocity} {b' : Angular} {E₁ E₂ J₁ : ℝ}

structure Control (u : ℝ → Velocity → ℝ) (T M J : ℝ) : Prop where
  peak : ∀ t ∈ Icc 0 T, ∀ v, u t v ≤ M
  fourth : ∀ t ∈ Icc 0 T, Relaxation.moment 4 (u t) ≤ J

theorem Control.restrict (h : Control u T M J) (ht : t ≤ T) : Control u t M J :=
  ⟨fun s hs => h.peak s (Icc_subset_Icc le_rfl ht hs),
    fun s hs => h.fourth s (Icc_subset_Icc le_rfl ht hs)⟩

theorem Control.shift (h : Control u T M J) (ht : t ∈ Icc 0 T) :
    Control (translateTime u t) (T-t) M J :=
  ⟨fun _ hs => h.peak _ (Icc_subset_Icc ht.1 le_rfl (add_time hs)),
    fun _ hs => h.fourth _ (Icc_subset_Icc ht.1 le_rfl (add_time hs))⟩

def growthCost (M : ℝ) := max 1 (π*4/3 + M^2)

theorem growth_one (M : ℝ) : 1 ≤ growthCost M := le_max_left _ _

theorem cubic (hf : LogSlice f c C a A L) (hu : ∀ v, f v ≤ M) :
    Expected volume (fun v => f v^3) (M^2) := by
  have hh : Expected volume f 1 := ⟨hf.density.integrable,hf.density.mass.le⟩
  refine ((hh.scale (sq_nonneg M)).trans (mul_one _).le).mono
    (hf.continuous.pow 3).measurable (fun v => (pow_pos (hf.density.pos _) _).le) (fun v => ?_)
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hf.density.pos v).le (hu _) _)
    (hf.density.pos v).le

theorem Control.growth (h : Control u T M J) (hu : LogSolution b γ u T c C a A L)
    (s : ℝ) (hs : s ∈ Icc 0 T) : CapMass.Growth (u s) 0 (growthCost M) 2 :=
  Seed.growth (SharpCooling.density (hu.slice s hs)) (cubic (hu.slice s hs) (h.peak s hs))
    (le_max_right _ _)

end EntropySeed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
