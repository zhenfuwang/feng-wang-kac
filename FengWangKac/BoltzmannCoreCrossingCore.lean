import FengWangKac.BoltzmannSpatialFloorCore
import FengWangKac.BoltzmannSpatialFloorCreation
import FengWangKac.BoltzmannMassCrossingBackground

/-! # A finite speed ball supplies the collision reservoir on a common interval -/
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
namespace CoreCrossing
open MassCrossing
open KineticBand
open FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}
variable {w₀ : Tuning κ ν₀}
open SharpCooling Partial CriticalStability
variable {j₀ : ℕ} {k₀ : ℝ}
variable {κ₀ κ₁ κ₂ κ₃ γ₂ γ₃ U₃ N₄ d₆ M₂ J₂ η₁ : ℝ} {w₁ : Tuning κ₀ ν₀}
variable {a₄ V₂ U₄ s₂ R₁ Y₃ N₅ κ₄ : ℝ} {n₆ n₇ : ℕ}
open Appendix.Regularized
variable {c₃ A₃ : ℝ}

def window (b : Angular) (U : ℝ) := 1/4/(SpatialFloor.fee b (2*U)+1)

theorem window_pos (b : Angular) (hU : 1 ≤ U) : 0 < window b U :=
  div_pos (by norm_num) (add_pos (SpatialFloor.fee_pos b (by linarith)) one_pos)

theorem hold (hu : LogSolution b γ u T c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hU : 1 ≤ U) (hc : 0 < c₀) (hcore : ∀ v, ‖v‖ ≤ 16 → c₀ ≤ u 0 v)
    (ht : T ≤ window b U)
    (hG : ∀ s ∈ Icc (0:ℝ) T, CapMass.Growth (u s) 0 (2*U) 2) :
    SpatialFloor.CoreOn u 0 T 10 (c₀/4) := by
  have hK : 1 ≤ 2*U := by linarith
  intro s hs v hv
  exact SpatialFloor.core hu hb hγ hG hK hc hcore hs
    ((le_div_iff₀' (add_pos (SpatialFloor.fee_pos b hK) one_pos)).mp (hs.2.trans ht)) hv

theorem stock_le (b : Angular) (hU : 1 ≤ U) (hc : 0 < c₀) :
    stock b U (c₀/4) 1 ≤ c₀/4 := by
  have hp := SpatialFloor.fee_pos b (by linarith : 1 ≤ 2*U)
  have hd : 0 ≤ SpatialFloor.fee b (2*U)*(1+1)+1 := by positivity
  unfold stock baseline
  refine (mul_le_of_le_one_right (Decay.amplitude_pos (by positivity : 0 < c₀/4)
    (SpatialFloor.fee b (2*U)*(1+1)+1) 1).le (exp_le_one_iff.mpr (by norm_num))).trans ?_
  simpa [Decay.amplitude] using Decay.amplitude_mono (by positivity : 0 ≤ c₀/4)
    hd (zero_le_one : (0:ℝ) ≤ 1)

theorem portion (hf : ∀ᵐ w ∂volume, ‖w‖ ≤ 10 → c₀/4 ≤ f w)
    (b : Angular) (hU : 1 ≤ U) (hc : 0 < c₀) :
    Reservoir f (stock b U (c₀/4) 1) := by
  intro x
  have he : good f (stock b U (c₀/4) 1) x =ᵐ[volume] background x := by
    filter_upwards [hf] with w hw
    apply propext
    exact ⟨fun h => h.1,fun h => ⟨h,(stock_le b hU hc).trans (hw (background_geometry h).1)⟩⟩
  rw [measureReal_def,measure_congr he,← measureReal_def,background,
    volume_velocity_ball _ (by norm_num)]
  exact half_le_self (by positivity)

end CoreCrossing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
