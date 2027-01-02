import FengWangKac.BoltzmannAdaptiveFocusFar
import FengWangKac.BoltzmannCriticalBandMotion

/-! # A uniform growth bound at an adaptive maximum while pressure is large -/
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
variable {j q θ₀ c₀ C₀ η₀ r₀ δ₀ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ Y₀ H₁ H₂ H₃ δ₁ : ℝ}
namespace AdaptiveFocus
open LocalMass.Interior CriticalBand CapMass

def cost (γ G H L C K κ α M : ℝ) :=
  nearCharge γ G H L K +
    FarDecay.factor G C * K * (FarDecay.toll K κ α * L^(-α) + M)

theorem motion (hg : Charges b ν₀ G) (hν : ν₀ ∈ Ioo (0:ℝ) 1)
    (hγ : VerySoft γ) (hk : 0 < κ) (he : κ = -(γ+ν₀))
    (hm : Mass f κ K) (hr : 0 < r) (hz : 16 ≤ Z)
    (hL : L = 16^6) (hu : L*r ≤ 1) (ha : 6*α = ν₀) (hQ : 16*L ≤ Z^3)
    (hx : Peak n (Z^3*r) r y f x) (hs : Slope n C) (h₀ : Tilt n H)
    (hp : pressure f r κ x ≤ M*Z^ν₀)
    (hi : Integrable (test f x r) (full b γ).law) :
    r^ν₀ * CapMass.motion b γ f x r ≤ cost γ G H L C K κ α M * r^κ := by
  have hz' : 0 < Z := by linarith
  have hh : Z^(-ν₀)*pressure f r κ x ≤ M := by
    rw [Real.rpow_neg hz'.le,inv_mul_le_iff₀ (by positivity),mul_comm]
    exact hp
  have hL' : 4 ≤ L := by rw [hL]; norm_num
  have hn := (hm.watch hr x _).near hi hm.density hg hγ h₀ hr hL' le_rfl hQ hx
  have hm' : r^ν₀*r^γ*r^κ = 1 := by
    rw [← Real.rpow_add hr,← Real.rpow_add hr,show ν₀+γ+κ = 0 by linarith,Real.rpow_zero]
  have hn' : r^ν₀ * CapMass.drift b γ f x r (localPairs x L r) ≤
      nearCharge γ G H L K*r^κ := by
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hn) (Real.rpow_nonneg hr.le _)).trans_eq ?_
    calc
      _ = nearCharge γ G H L K*r^κ*(r^ν₀*r^γ*r^κ) := by unfold nearCharge; ring
      _ = _ := by rw [hm',mul_one]
  have hG := FarDecay.factor_pos (one_pos.trans_le hg.size) (zero_le_one.trans hs.size)
  have hK := hm.pos
  have hf := far hg hν hγ hk he hm hr hz hL hu ha hx hs hi
  have hf' := hf.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) (by positivity))
  rw [split_motion hi L,mul_add,cost]
  linarith only [hn',hf']

end AdaptiveFocus
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
