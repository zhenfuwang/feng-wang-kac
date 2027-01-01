import FengWangKac.BoltzmannCriticalBandVanish

/-! # Polynomial dependence of the reserved angular aperture on the height threshold -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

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
namespace CriticalBand
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
open LocalMass.Interior

theorem aperture (hl : 0 < l) (hj : 2*P < j) (hj₀ : 0 < j) (ν₀ G X D : ℝ) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), Choice l D ν₀ G P X ρ (ρ^(2:ℝ)) (ρ^(-j)) (ρ^(2:ℝ)) := by
  have h₁ := ((Power.const G).mul ((Power.const (π*4/3)).mul (Power.base 2))).small
    (δ := 1) (by norm_num)
  have h₂ := (((Power.const (D*32)).div (Power.base (-j))).mul
    ((Power.const X).mul (Power.nested 2 (1-P)))).small (δ := 1) (by linarith)
  have h₃ := (Power.base 2).small (δ := 1) (by norm_num)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,
    ((h₁.add h₂).add h₃) _ (bandFloor_pos hl ν₀)] with ρ hr hh
  refine ⟨Real.rpow_pos_of_pos hr.1 _,?_,Real.rpow_pos_of_pos hr.1 _,?_⟩
  · exact (Real.rpow_zero ρ).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 (by linarith))
  rwa [Real.rpow_one] at hh

structure Aperture (P ν₀ j a ℓ q m : ℝ) : Prop where
  ratio : 0 < j
  thin : 2*P < j
  large : j < a
  delay : j*ν₀+2 < m
  narrow : m < a*ν₀
  split : 5*a+m < ℓ
  width : ℓ < q
  remote : m < q*ν₀
  shift : a+m < q

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
