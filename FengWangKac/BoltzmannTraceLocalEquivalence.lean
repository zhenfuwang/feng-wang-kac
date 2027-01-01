import FengWangKac.BoltzmannTraceLocalRegular

/-! # Four unweighted tests equivalent to regularity at the tested time -/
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
namespace Single
open Partial
variable {n₂ n₃ n₄ : ℕ}

open CriticalTrace LorentzTrace
variable (p₀ : Plan κ ν₀)

theorem trade_at (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (ht : 0 < T) :
    Trade (u T) κ 0 p₀.index ↔ LocallyBounded u T := by
  refine ⟨p₀.regular hl hb hk he ht,fun h => ?_⟩
  have hf := hl.density T ht.le
  exact (summed_zero hf hk p₀.index_pos (p₀.lorentz hl hb hk he ht h)).thin.trade hf
    (by linarith) p₀.index_pos

theorem thin_at (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (ht : 0 < T) :
    Thin (u T) κ 0 p₀.index ↔ LocallyBounded u T := by
  have hf := hl.density T ht.le
  exact ⟨fun h => p₀.regular hl hb hk he ht (h.trade hf (by linarith) p₀.index_pos),
    fun h => (summed_zero hf hk p₀.index_pos (p₀.lorentz hl hb hk he ht h)).thin⟩

theorem summed_at (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (ht : 0 < T) :
    Summed (u T) κ 0 (index p₀.index) ↔ LocallyBounded u T := by
  exact ⟨fun h => (thin_at p₀ hl hb he hk ht).mp h.thin,
    fun h => summed_zero (hl.density _ ht.le) hk p₀.index_pos (p₀.lorentz hl hb hk he ht h)⟩

theorem lorentz_at (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (ht : 0 < T) :
    Lorentz (u T) κ 0 (index p₀.index) ↔ LocallyBounded u T := by
  exact ⟨fun h => (summed_at p₀ hl hb he hk ht).mp
    (summed_zero (hl.density _ ht.le) hk p₀.index_pos h),p₀.lorentz hl hb hk he ht⟩

end Single
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
