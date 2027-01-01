import FengWangKac.BoltzmannCriticalBandDynamic

/-! # A common family of pressure and contact bounds for all large velocities -/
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

variable {w₀ : Indices γ₁ ν₀}

theorem Margin.family (h : Margin w₀ κ μ θ) (hc : 0 < c₀) (hl : 0 < l)
    (hτ : 0 < τ) (hM : 1 ≤ M) (hb : 1 ≤ B₀) (hγ : VerySoft γ)
    (hG : 1 ≤ G) (hH : 1 ≤ H) (C : ℝ) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∃ P δ α,
      LocalBounds κ ν₀ γ G H M (ρ^(-μ)) τ B₀ P δ (ρ^(-w₀.q)) (ρ^(-1:ℝ)) α ∧
      Parameters w₀.n κ ν₀ (CapMass.nearCost γ G) H C G c₀ P (3*ρ^(-θ)) δ
        (rate c₀ l ν₀ (3*ρ^(-θ))) (ρ^w₀.m) (ρ^(-1:ℝ)) (ρ^(-w₀.k)) (ρ^(-w₀.j))
        (ρ^(-w₀.ℓ)) (ρ^(-w₀.q)) := by
  let α := power w₀ μ
  have hα : 0 < α := h.loss.power_pos
  have hm := zero_lt_one.trans_le hM
  have h₀ := zero_lt_one.trans_le hb
  have hf := factor_pos hm hα κ
  let Z := (2:ℝ)^κ * (B₀*2)
  have hz : 0 ≤ Z := by unfold Z; positivity
  let P := M+Z+factor κ M α
  have hp : 0 < P := by unfold P; positivity
  have hh := Kato.fee_nonneg hγ (zero_le_one.trans hG) (zero_le_one.trans hH) hp.le ν₀
  obtain ⟨a,ha,ha'⟩ := duration hh
  let δ := min a τ
  have hδ : 0 < δ := lt_min ha hτ
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,
    h.tune hc hl hδ hp (CapMass.nearCost γ G) H C G] with ρ hr hw
  have hr' := hr.1
  have hu : 1 ≤ ρ^(-μ) := (Real.rpow_zero ρ).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 (neg_nonpos.mpr h.positive.le))
  refine ⟨_,_,α,⟨hα,by positivity,?_,?_,?_,h.spatial hM hb hr⟩,hw⟩
  · exact (mul_le_of_le_one_right hδ.le
      (Real.rpow_le_one hr.1.le hr.2 h.positive.le)).trans (min_le_right _ _)
  · exact (by unfold P; linarith : M ≤ P).trans (le_mul_of_one_le_right hp.le hu)
  · rw [rescale_fee hr.1]
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hh).trans ha'

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
