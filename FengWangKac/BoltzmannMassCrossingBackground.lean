import FengWangKac.BoltzmannMassCrossingAnchor
import FengWangKac.BoltzmannSpatialFloorGaussian

/-! # An occupied reservoir and a common Gaussian floor up to the stopping time -/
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
namespace MassCrossing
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

def baseline (b : Angular) (U c A : ℝ) :=
  Decay.amplitude c (SpatialFloor.fee b (2*U)*(1+A)+1) 1

def stock (b : Angular) (U c A : ℝ) := baseline b U c A * exp (-A*10^2)

theorem baseline_pos (hc : 0 < c₀) (b : Angular) (U A₀ : ℝ) : 0 < baseline b U c₀ A₀ :=
  Decay.amplitude_pos hc _ _

theorem stock_pos (hc : 0 < c₀) (b : Angular) (U A₀ : ℝ) : 0 < stock b U c₀ A₀ :=
  mul_pos (baseline_pos hc _ _ _) (exp_pos _)

theorem portion (hf : ∀ᵐ w ∂volume, bell (baseline b U c₀ A₀) A₀ w ≤ f w)
    (hc : 0 < c₀) (ha : 0 < A₀) : Reservoir f (stock b U c₀ A₀) := by
  intro x
  have he : good f (stock b U c₀ A₀) x =ᵐ[volume] background x := by
    filter_upwards [hf] with w hw
    apply propext
    refine ⟨fun h => h.1,fun h => ⟨h,le_trans ?_ hw⟩⟩
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (norm_nonneg _)
        (background_geometry h).1 2) (neg_nonpos.mpr ha.le))) (baseline_pos hc _ _ _).le
  rw [measureReal_def,measure_congr he,← measureReal_def,background,
    volume_velocity_ball _ (by norm_num)]
  exact half_le_self (by positivity)

theorem lower (hl : S.Limit φ u) (hu : LogSolution b γ q₁ T c C a A L)
    (he : q₁ 0 = f) (hU : 1 ≤ U) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : 0 < c₀) (ha : 0 < A₀) (hi : ∀ v, bell c₀ A₀ v ≤ f v)
    (ht : T ≤ 1) (h : ∀ s ∈ Icc (0:ℝ) T, CapMass.Growth (u s) 0 (2*U) 2) :
    ∀ s ∈ Icc (0:ℝ) T, ∀ v, bell (baseline b U c₀ A₀) A₀ v ≤ q₁ s v := by
  have hh := fun s hs => CapMass.MorreyData.growth_congr (h s hs) (hl.agreement hu he hs)
  have hK : 1 ≤ 2*U := by linarith
  have hfee := SpatialFloor.fee_pos b hK
  have hd : 0 < SpatialFloor.fee b (2*U)*(1+A₀)+1 := by positivity
  intro s hs v
  refine (mul_le_mul_of_nonneg_right (Decay.amplitude_mono hc.le hd.le (hs.2.trans ht))
    (exp_pos _).le).trans ?_
  exact SpatialFloor.propagate hu hb S.soft hh hK hc ha (by rwa [he]) (lt_add_one _) hs v

end MassCrossing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
