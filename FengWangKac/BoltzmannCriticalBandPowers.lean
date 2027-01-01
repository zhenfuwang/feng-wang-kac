import FengWangKac.BoltzmannCriticalBandAperture

/-! # Explicit scale separation for the all-partner pressure penalty -/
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

theorem powers (hν : 0 < ν₀) (P : ℝ) : ∃ j a ℓ q m, Aperture P ν₀ j a ℓ q m := by
  let j := max 0 (2*P)+1
  let m := j*ν₀+3
  let a := max j (m/ν₀)+1
  let ℓ := 5*a+m+1
  let q := max ℓ (max (m/ν₀) (a+m))+1
  have ha : m/ν₀ < a := (le_max_right _ _).trans_lt (lt_add_one _)
  have hq : max (m/ν₀) (a+m) < q := (le_max_right _ _).trans_lt (lt_add_one _)
  exact ⟨j,a,ℓ,q,m,(le_max_left _ _).trans_lt (lt_add_one _),
    (le_max_right _ _).trans_lt (lt_add_one _),(le_max_left _ _).trans_lt (lt_add_one _),
    by unfold m; linarith,(div_lt_iff₀ hν).mp ha,lt_add_one _,
    (le_max_left _ _).trans_lt (lt_add_one _),(div_lt_iff₀ hν).mp
      ((le_max_left _ _).trans_lt hq),(le_max_right _ _).trans_lt hq⟩

theorem Aperture.fee (h : Aperture P ν₀ j a ℓ q m) (G H K : ℝ) :
    LowerOrder (fun ρ => InteriorTrace.fee G (ρ^(-a)) (ρ^(-ℓ)) (ρ^(-q)) H K K ν₀) m := by
  have h₁ := (((Power.const (10000000*128*G)).mul
    (((Power.base (-a)).pow 5).div (Power.base (-ℓ)))).mul (Power.const K)).small
      (δ := m) (by push_cast; linarith only [h.split])
  have h₂ := (((Power.const (10000000*128*G)).mul (Power.nested (-a) (-ν₀))).mul
    (Power.const K)).small (δ := m) (by linarith only [h.narrow])
  have h₃ := ((Power.const (128*(128*16^3*K)*G)).mul (Power.nested (-q) (-ν₀))).small
    (δ := m) (by linarith only [h.remote])
  have h₄ := ((Power.const (H*G)).mul ((Power.base (-a)).div (Power.base (-q)))).small
    (δ := m) (by linarith only [h.shift])
  simpa only [InteriorTrace.fee,variationCost,mul_add,add_mul] using
    ((h₁.add h₂).add h₃).add h₄

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
