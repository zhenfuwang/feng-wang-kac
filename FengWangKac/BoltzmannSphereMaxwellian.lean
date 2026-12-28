import FengWangKac.BoltzmannSphereEnlarge
import FengWangKac.BoltzmannSphereThermal

/-! # Hard sphere convergence to the Maxwellian selected by the initial data -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}
open Metric
variable {U₀ : Orthogonal} {T₀ T₁ T₂ : Velocity → Velocity} {w' v' z'v : Velocity}
variable {κ : Velocity → ℝ} {φ : ℕ → ℕ} {μ' : Measure Pair}
variable {scale : ℕ → ℝ} {seq' : ℕ → Velocity → ℝ}

def MaxwellianLimit (u : ℝ → Velocity → ℝ) : Prop :=
  0 < heat (u 0) ∧
  let g := equilibriumDensity (u 0)
  ∃ δ > (0:ℝ), (∀ t, 0 ≤ t →
      velocityEntropy (u t) g ≤ velocityEntropy (u 0) g * exp (-δ*t)) ∧
    ∃ c C a A, ExponentialRelaxation u g c C a A (√(2 * velocityEntropy (u 0) g)) (δ/2)

theorem maxwellian_limit (hu : GlobalReference sphereRate u c C a A) : MaxwellianLimit u := by
  have h₀ := hu.curve 0 le_rfl
  have hf := h₀.bounds 0 (left_mem_Icc.mpr le_rfl)
  have hp := h₀.density 0 (left_mem_Icc.mpr le_rfl)
  have hτ := density_heat_pos hf hp
  have ht := shifted_bounds (thermalScale_pos hτ)
    (by positivity : 0 < 1/(2*heat (u 0))) (bulk (u 0))
  obtain ⟨δ,hδ,hd,hr⟩ := exponential_common (g := equilibriumDensity (u 0)) hu ht
    (thermal_density hτ _) (continuous_thermal _ _).measurable (thermal_equilibrium _ _)
    (matching_eq hf hp)
  exact ⟨hτ,δ,hδ,hd,_,_,_,_,hr⟩

end HardRelaxation

end FengWangKac.Boltzmann
