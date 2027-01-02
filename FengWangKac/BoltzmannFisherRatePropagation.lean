import FengWangKac.BoltzmannFisherRateExclusion
import FengWangKac.BoltzmannFreeConeChange

/-! # Backward persistence of high caps from bounds at all larger radii -/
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
namespace FisherRate
open LocalMass.Interior CriticalBand Sharp.Rosenthal
open LocalFisher LossWindow CapMass
open Appendix.Regularized

theorem boosted (hr : 0 < r) (ha : 0 < α) (hK : 1 ≤ K)
    (hc : ∀ R ≥ 2*r, CapMass.peak f R ≤ K*R^κ) :
    CapMass.Growth f (2*r) (K*r^(-α)) (κ+α) := by
  intro R hR hR' _
  refine (hc R hR').trans ?_
  rw [Real.rpow_add hR,Real.rpow_neg hr.le,
    show K*(r^α)⁻¹*(R^κ*R^α) = K*R^κ*(R^α/r^α) by ring]
  exact le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hK) (by positivity))
    ((one_le_div (by positivity)).mpr (Real.rpow_le_rpow hr.le (by linarith) ha.le))

theorem persist (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Charges b ν₀ G) (hu : ν₀ < 1)
    (hr : 0 < r) (he : κ = -(γ+ν₀)) (hk : 0 < κ)
    (hs : 16^6*r ≤ 1) (hK : 1 ≤ K) (hs₀ : 0 ≤ s₀)
    (hc : ∀ z ∈ Icc s₀ t, ∀ R ≥ 2*r, CapMass.path u R z ≤ K*R^κ)
    (hd : d * FreeCone.speed γ G κ (ν₀/12) ≤ 1/2)
    (ht : t-s₀ = d*r^ν₀/K) (hv : K*r^κ < CapMass.path u r t) :
    ∀ z ∈ Ioo s₀ t, K*r^κ/2 < CapMass.path u r z := by
  intro z hz
  have ha : 0 < ν₀/12 := by linarith [hb.exponent.1]
  have hK' := one_pos.trans_le hK
  have hG := one_pos.trans_le hg.size
  have hC := FreeCone.speed_pos S.soft hG ha κ
  have h₁ := FreeCone.change hl hb hg hu hr he hk (show 6*(ν₀/12+ν₀/12) = ν₀ by ring)
    hs hK (hs₀.trans hz.1.le) hz.2.le (fun w hw =>
      boosted hr ha hK (hc w ⟨hz.1.le.trans hw.1,hw.2⟩))
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right
    (sub_le_sub_left hz.1.le _) (by positivity))
  rw [ht,show d*r^ν₀/K*(FreeCone.speed γ G κ (ν₀/12)*K^2*r^κ/r^ν₀) =
    d * FreeCone.speed γ G κ (ν₀/12)*(K*r^κ) by field_simp] at h₂
  linarith only [hv,h₂,mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ K*r^κ)]

end FisherRate
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
