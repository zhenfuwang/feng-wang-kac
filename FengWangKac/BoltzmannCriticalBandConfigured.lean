import FengWangKac.BoltzmannCriticalBandDegree

/-! # The differential penalty with specified scales -/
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

theorem configured (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Charges b ν₀ G) (hν : ν₀ < 1) (hk : 0 < κ) (hu : κ ≤ 3)
    (he : κ = -(γ+ν₀)) (hp : (κ-3)*(1-P) = κ)
    (hs : 0 ≤ s) (hm : ∀ t ∈ Icc s T, Mass (u t) κ K)
    (hw : ∀ t ∈ Icc s T, BalanceTail.Decay (u t) P X)
    (hn : 3 ≤ n) (hε : 0 < ε)
    (hC : Slope n C) (hH : Tilt n H) (hc : Choice l D ν₀ G P X ε δ J ξ)
    (h : Scales G (C*K) K ν₀ J ξ A L Q c) :
    Penalized u n κ ν₀ ε Q (damping c ε K Q) (nearCharge γ G H L K + c*K) (Ioc s T) := by
  have hQ : 1 ≤ Q := by linarith [h.large,h.far,h.focus]
  have hq := zero_lt_one.trans_le hQ
  intro r hr y
  have hsub : Ioc s T ⊆ Ioi (0:ℝ) := fun _ ht => hs.trans_lt ht.1
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_mono
    (Measure.restrict_mono hsub le_rfl)
    (evolution_ae hl hb hν (mul_pos hq hr) hr (by omega : 1 ≤ n) y)] with t ht ht'
  obtain ⟨x,hx,hx'⟩ := ht'
  intro hz
  rw [hx']
  exact damping_at_peak hb hg S.soft hk hu he (hm t (Ioc_subset_Icc_self ht))
    (hw t (Ioc_subset_Icc_self ht)) hp hc hε hC hH hn h hr hx hz
    (CapMass.test_int hl hb hν (hs.trans ht.1.le) hr x)

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
