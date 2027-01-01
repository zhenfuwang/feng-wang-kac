import FengWangKac.BoltzmannKineticBandCost

/-! # Transfer of the entire localized collision estimate to less singular kinetic powers -/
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
namespace KineticBand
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

def restrict (w₁ : Tuning κ₀ ν₀) (h : κ ≤ κ₀) : Tuning κ ν₀ where
  k := w₁.k
  b := w₁.b
  j := w₁.j
  p := w₁.p
  s := w₁.s
  n := w₁.n
  band := w₁.band
  radius := w₁.radius
  far := w₁.far
  gains := by linarith only [w₁.gains,mul_le_mul_of_nonneg_left h (zero_lt_one.trans w₁.radius_pos).le]
  discount := by linarith only [w₁.discount,mul_le_mul_of_nonneg_left h (zero_lt_one.trans w₁.radius_pos).le]
  weight := w₁.weight
  near := by linarith only [w₁.near,mul_le_mul_of_nonneg_left h (zero_lt_one.trans w₁.radius_pos).le]
  outer := w₁.outer
  remote := w₁.remote
  width := by linarith only [w₁.width,mul_le_mul_of_nonneg_left h (zero_lt_one.trans w₁.radius_pos).le]
  index := w₁.index

theorem order_le (w₁ : Tuning κ₀ ν₀) (h : κ ≤ κ₀) :
    entryOrder (restrict w₁ h) ≤ entryOrder w₁ := by
  have hp := zero_lt_one.trans (w₁.radius_pos.trans (w₁.far.trans w₁.split))
  change w₁.s+6*w₁.p*κ ≤ w₁.s+6*w₁.p*κ₀
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity))

theorem charges_le (h : κ ≤ κ₀) (hα : 0 < α)
    (hN : 0 ≤ N) (hN' : N ≤ N₀) (hC : 0 ≤ C) (hG : 0 < G)
    (hc : 0 < c₀) (hB : 1 ≤ B) (hK : 1 ≤ K) (hL : 0 < L)
    (hE : 0 ≤ E) (hE' : E ≤ E₀) (H ν₀ : ℝ) :
    chargesTotal N H C G c₀ B κ ν₀ α L K E ≤
      chargesTotal N₀ H C G c₀ B κ₀ ν₀ α L K E₀ := by
  have h₁ := factor_pos hG hC
  have h₂ := FarDecay.toll_pos hB hα κ
  have h₃ := FarDecay.toll_pos hB hα κ₀
  have h₄ := blur_pos
  have h₅ : FarDecay.toll B κ α ≤ FarDecay.toll B κ₀ α :=
    add_le_add (mul_le_mul_of_nonneg_left (shells_le h hα) (by positivity)) le_rfl
  have ht : (2*H*E)^2 ≤ (2*H*E₀)^2 := by
    rw [mul_pow,mul_pow (2*H)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hE hE' _) (sq_nonneg _)
  have hE₀ := hE.trans hE'
  unfold chargesTotal
  exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right hN' (by positivity)) ht
    (sq_nonneg _) (mul_nonneg (hN.trans hN') (by positivity)))
    (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hE' h₁.le)
      (mul_le_mul_of_nonneg_right h₅ (by positivity)) (by positivity) (by positivity))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE' (by norm_num)) (by positivity)))

theorem gear (hw : Gear n κ₀ ν₀ α N₀ H C G c₀ B Y d ε R K J L Q Z₁ r)
    (h : κ ≤ κ₀) (hα : 0 < α) (hN : 0 ≤ N) (hN' : N ≤ N₀)
    (hC : 0 ≤ C) (hG : 0 < G) (hc : 0 < c₀) (hB : 1 ≤ B) :
    Gear n κ ν₀ α N H C G c₀ B Y d ε R K J L Q Z₁ r := by
  have hr := hw.geometry.radius
  have hR := zero_lt_one.trans_le hr
  have hε := hw.positive
  have hL : 0 < L := by linarith only [hw.geometry.cover]
  have hR' := Real.rpow_le_rpow_of_exponent_le hr h
  have hE : 0 ≤ localSize n ε R κ := by unfold localSize; positivity
  have hE' : localSize n ε R κ ≤ localSize n ε R κ₀ :=
    mul_le_mul_of_nonneg_left hR' (by positivity)
  refine ⟨hw.geometry,hw.strict,hε,(charges_le h hα hN hN' hC hG hc hB hw.geometry.band
    hL hE hE' H ν₀).trans hw.errors,?_,hw.short,?_,hw.root,hw.aperture,hw.radius,hw.width⟩
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hR' (zero_le_one.trans hB)) (by positivity)) hw.locate
  have hh := hw.remote
  unfold remoteSize localSize at hh ⊢
  rw [mul_right_comm _ (R^κ₀)] at hh
  rw [mul_right_comm _ (R^κ)]
  exact mul_le_mul_of_nonneg_right (le_of_mul_le_mul_right hh (by positivity)) (by positivity)

end KineticBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
