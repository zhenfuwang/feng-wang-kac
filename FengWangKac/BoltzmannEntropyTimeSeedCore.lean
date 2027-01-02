import FengWangKac.BoltzmannEntropyTimeSeedDisk
import FengWangKac.BoltzmannSpatialFloorCore

/-! # A uniform positive core throughout the delayed interval -/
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

theorem after (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1)
    (hJ : 0 < J) (hM : 0 < M) (hδ : 0 < δ) :
    ∃ c₀ > (0:ℝ), ∀ ⦃γ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      LogSolution b γ u T c C a A L → VerySoft γ → Control u T M J →
      CoreOn u δ T 10 c₀ := by
  let X := SpatialFloor.fee b (growthCost M)+1
  have hx : 0 < X := add_pos (SpatialFloor.fee_pos b (growth_one M)) one_pos
  let τ := min δ ((1/4)/X)
  have ht : 0 < τ := lt_min hδ (by positivity)
  have ht' : τ ≤ δ := min_le_left _ _
  have ht'' : X*τ ≤ 1/4 := (le_div_iff₀' hx).mp (min_le_right _ _)
  obtain ⟨c₀,hc,h⟩ := disk hb hν hJ hM ht
  refine ⟨c₀/4,by positivity,?_⟩
  intro γ T c C a A L u hu hγ hU t h₁ v hv
  have hs : t-τ ∈ Icc 0 T := ⟨sub_nonneg.mpr (ht'.trans h₁.1),
    (sub_le_self _ ht.le).trans h₁.2⟩
  obtain ⟨s,hs',hh⟩ := h (shifted_log hu hs) hγ (hU.shift hs) (by linarith [h₁.2])
  let t₀ := t-τ+s
  have h₂ : t₀ ∈ Icc 0 t := ⟨add_nonneg hs.1 hs'.1,by unfold t₀; linarith [hs'.2]⟩
  have h₃ : t₀ ∈ Icc 0 T := ⟨h₂.1,h₂.2.trans h₁.2⟩
  have h₄ : X*(t-t₀) ≤ 1/4 := (mul_le_mul_of_nonneg_left
    (by unfold t₀; linarith [hs'.1] : t-t₀ ≤ τ) hx.le).trans ht''
  have hu' := shifted_log hu h₃
  have hj := SpatialFloor.core hu' hb.folded hγ ((hU.shift h₃).growth hu')
    (growth_one M) hc (by simpa only [translateTime,add_zero] using hh)
    ⟨sub_nonneg.mpr h₂.2,sub_le_sub h₁.2 le_rfl⟩ h₄ hv
  simpa only [translateTime,add_sub_cancel] using hj

end EntropySeed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
