import FengWangKac.BoltzmannHSEayBudget

/-! # Homogeneous orders of the five error terms -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Layout
variable (Δ : Layout ν₀)

theorem power_freezing (G : ℝ) :
    Power (fun r => freezingCost (Δ.split r) G) (-5*Δ.a) := by
  have hp := Power.base (-Δ.a)
  have hc := Power.const
  convert (((((hc 5120).mul (((hc 8).mul hp).pow 3)).mul (hc 11264)).mul hp).mul
    (hc G)).mul hp using 1
  ring

theorem power_taper (G : ℝ) :
    Power (fun r => taperCost (Δ.split r) G) (-Δ.a) := by
  convert ((Power.const 287000).mul (Power.base (-Δ.a))).mul (Power.const G) using 1
  ring

theorem power_near (G : ℝ) :
    Power (fun r => near_cost (Δ.range r) G) (-3*Δ.d) := by
  have hp := Power.base (-Δ.d)
  have hc := Power.const
  convert ((hc 5120).mul (((hc 16).mul hp).pow 3)).mul (hc G) using 1
  ring

theorem power_localized (H₀ : Setup u ν₀ X t) :
    Power (fun r => localizedCost H₀.γ ν₀ H₀.G (Δ.range r) (Δ.inner r))
      (-3*Δ.d+Δ.c*(-1-2*ν₀)-Δ.d*(2+ν₀)) := by
  have hp := ((Δ.power_near H₀.G).mul (Power.nested Δ.c (H₀.γ+1))).mul
    (Power.nested (-Δ.d) (2+ν₀))
  convert hp using 1
  rw [H₀.identity]
  ring

def factor (H₀ : Setup u ν₀ X t) (r : ℝ) :=
  2*Δ.wait r*H₀.B*H₀.ceiling*1

theorem power_factor (H₀ : Setup u ν₀ X t) :
    Power (Δ.factor H₀) (-Δ.e) := by
  have hc := Power.const
  convert ((((hc 2).mul (Power.base (-Δ.e))).mul (hc H₀.B)).mul
    (hc H₀.ceiling)).mul (hc 1) using 1
  ring

theorem power_bound (M : ℝ) :
    Power (Δ.bound M) ((1-Δ.d)*(Δ.α-(2+ν₀))) :=
  ⟨M,fun _ _ => rfl⟩

end Layout
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
