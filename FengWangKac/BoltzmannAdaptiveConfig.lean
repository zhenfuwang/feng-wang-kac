import FengWangKac.BoltzmannAdaptiveWidth

/-! # Choosing all collision parameters at high pressure -/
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
namespace Adaptive
open Partial
variable {n₂ n₃ n₄ : ℕ} {β₀ γ₂ j₀ l₀ X₁ M₀ M₁ Y₁ Y₂ D₃ θ₁ θ₂ V₀ V₁ P₃ N₃ ε₁ ε₂ : ℝ}

/-- Sufficient conditions for a positive-motion bound at all times and
a quantitative negative drift whenever the single tail test succeeds. -/
structure Config (γ ν₀ κ l D G C H K B P ε d N Q : ℝ) : Prop where
  width : 4096 ≤ Q
  data : ∃ A L J c Y, Choice l D ν₀ G P 1 ε (ε^(2:ℝ)) J (ε^(2:ℝ)) ∧
    Scales G (C*K) K ν₀ J (ε^(2:ℝ)) A L Q c ∧ Transport κ ν₀ K B ε L N Q Y ∧
    nearCharge γ G H L K + c*K + 4*K/d*(K/ε) ≤ c*Y

def threshold (γ G H K B L c ε d : ℝ) :=
  32*B*(nearCharge γ G H L K/c + c*K/c + (4*K/d*(K/ε))/c)

theorem configure (hν : ν₀ ∈ Ioo (0:ℝ) 1) (hB : 1 ≤ B) (hK : 1 ≤ K)
    (hg : 1 ≤ G) (hC : 1 ≤ C) (hε : 0 < ε)
    (hc : Choice l D ν₀ G P 1 ε (ε^(2:ℝ)) J (ε^(2:ℝ)))
    (hs : Scales G (C*K) K ν₀ J (ε^(2:ℝ)) A L R c)
    (hN : 4096 ≤ N) (hR : R ≤ N)
    (h₀ : 32*B ≤ N) (h₁ : 32*B*(factor κ K 1*L) ≤ N)
    (h₂ : (32*B*factor κ K (saving ν₀/4)*(K/ε)^(saving ν₀/4))^2 ≤ N)
    (h₃ : threshold γ G H K B L c ε d ≤ N) :
    ∃ Q, Config γ ν₀ κ l D G C H K B P ε d N Q := by
  obtain ⟨Q,hQ,h⟩ := transport hν hB hK hε hN h₀ h₁ h₂
  have hK' := zero_lt_one.trans_le hK
  have hC' := zero_lt_one.trans_le hC
  have hB' := zero_lt_one.trans_le hB
  have h₄ := widen hs (zero_le_one.trans hg) (by positivity) hK'.le hν.1 (hR.trans hQ)
  refine ⟨Q,h.width,A,L,J,c,_,hc,h₄,h,?_⟩
  unfold threshold at h₃
  rw [← add_div,← add_div] at h₃
  exact (div_le_iff₀' hs.discount).mp ((le_div_iff₀' (by positivity)).mpr h₃)

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
