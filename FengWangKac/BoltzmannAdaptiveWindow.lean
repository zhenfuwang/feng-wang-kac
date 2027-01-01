import FengWangKac.BoltzmannAdaptiveComparison
import FengWangKac.BoltzmannAdaptiveSpatial

/-! # Comparability of the truncated potential in the terminal cone -/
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

def Window (u : ℝ → Velocity → ℝ) (κ ν₀ τ B T : ℝ) :=
  ∀ t₀ t₁, 0 ≤ t₀ → t₁ ≤ T → ∀ r > (0:ℝ), T-t₀ ≤ r^ν₀/4 → t₁-t₀ ≤ τ*r^ν₀ →
    ∀ y, ∀ t ∈ Icc t₀ t₁, ∀ z ∈ Icc t₀ t₁,
      1 + pressure (u t) r κ y ≤ B*(1 + pressure (u z) r κ y)

theorem window (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Charges b ν₀ G) (hν : ν₀ < 1) (hk : 2 ≤ κ) (hu : κ ≤ 3)
    (he : κ = -(γ+ν₀)) (hK : 1 ≤ K)
    (hm : Cone u κ ν₀ T K) :
    ∃ τ B, 0 < τ ∧ 1 ≤ B ∧ Window u κ ν₀ τ B T := by
  let n : ℕ := 3
  let Q : ℝ := 512
  obtain ⟨C,hC⟩ := slope_exists n
  obtain ⟨H,hH⟩ := tilt n
  have hq : 1 ≤ Q := by norm_num [Q]
  have hq' := zero_lt_one.trans_le hq
  have hk' : 0 < κ := by linarith
  have hv := variation_nn S.soft hg.size hH.size hK ν₀ C Q
  have hh : 0 ≤ CriticalBand.charge γ ν₀ G H C K Q := by unfold CriticalBand.charge; positivity
  have hc := CriticalBand.cost_pos hb.exponent.1 κ
  have hF : 0 ≤ InteriorTrace.price n Q := by unfold InteriorTrace.price; positivity
  obtain ⟨τ,hτ,hτ'⟩ := duration (mul_nonneg hc.le hh)
  refine ⟨τ,4+4*InteriorTrace.price n Q,hτ,by linarith,?_⟩
  intro t₀ t₁ ha hb' r hr hcone htime y t ht z hz
  have hs' := ha
  have h₀ := (pressure_lip hl hk' hr y).continuousOn.mono
    (show Icc t₀ t₁ ⊆ Ici 0 from fun _ h => hs'.trans h.1)
  obtain ⟨t',ht',hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t,ht⟩ h₀
  have hm' := fun w (hw : w ∈ Icc t₀ t₁) => hm r hr w (Icc_subset_Icc ha hb' hw)
    (by linarith only [hcone,hw.1])
  have hp := pressure_nn (hm' t' ht').density r κ y
  have ht₁ := ht.1.trans ht.2
  have hosc := oscillation hl hb hg hν hk' hu he hs' hm' hC hH le_rfl
    (show 512 ≤ Q from le_rfl) hr (fun _ hw => hmax hw) ht' hz
  have hsum := sum (hm' t' ht').density (hm' z hz).density hk hu hr hq
    le_rfl hb.exponent.1 (mul_nonneg (mul_nonneg hh (by positivity))
      (sub_nonneg.mpr ht₁)) hosc
  exact (add_le_add le_rfl (hmax ht)).trans (absorb hc.le hh
    (pressure_nn (hm' z hz).density _ _ _) hp hF hτ' htime (by positivity) hsum)

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
