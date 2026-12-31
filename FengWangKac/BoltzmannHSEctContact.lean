import FengWangKac.BoltzmannHSEcsRelease

/-! # A fixed-partner far field bound with local and remote mass allowances -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ : ℝ}
open Fisher.LocalCap
namespace Kato
namespace InteriorTrace
open Frozen

variable {F₀ : Velocity → ℝ} {Q N₀ B₀ R₀' H₀ θ₀ ξ₀ ν V E E₀ F₁ G₀ U₀ : ℝ}
structure Allowance (ψ f : Velocity → ℝ) (x : Velocity) (r A Q H E U : ℝ) : Prop where
  size : A ≤ Q
  price : 0 ≤ H
  prox : 0 ≤ E
  remote : 0 ≤ U
  shifts : ShiftBound ψ f x r Q H
  center : (∫ v in closedBall x (8*A*r), f v) ≤ 128*(8*A)^3*E
  near : ∀ z, ‖z-x‖ ≤ 2*Q*r → (∫ v in closedBall z (16*r), f v) ≤ 128*16^3*E
  all : ∀ z, (∫ v in closedBall z (16*r), f v) ≤ 128*16^3*U

def fee (G A L Q H E U ν₀ : ℝ) :=
  variationCost 128 G A L ν₀ * E + 128*(128*16^3*U)*G*Q^(-ν₀) + H*G*(A/Q)

theorem Allowance.fee_nonneg (h : Allowance ψ f x r A Q H E U)
    (hg : 1 ≤ G) (ha : 2 ≤ A) (hL : 16*A ≤ L) (ν₀ : ℝ) :
    0 ≤ fee G A L Q H E U ν₀ := by
  have he := h.prox
  have hu := h.remote
  have hh := h.price
  have hq : 0 < Q := by linarith [h.size]
  have ha' : 0 < A := by linarith
  have hv := price_nn (by norm_num : (1:ℝ) ≤ 128) hg ha hL ν₀
  unfold fee
  positivity
theorem contact_bound (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hγ : VerySoft γ) (hf : Density f) (hp : Probe r ψ)
    (hZ : Z = sample ψ f x) (hZ' : 0 ≤ Z)
    (hX : X = 1+‖x‖) (hκ : 0 < κ) (hw : ‖w‖ ≤ 10 → κ ≤ f w)
    (hc : Allowance ψ f x r A Q H E U)
    (hK : 1 ≤ K) (hA : 16*X*K ≤ A) (hL : 16*A ≤ L) (ht : 2*(K*r) ≤ 1)
    (hd : L*r ≤ ‖x-w‖) :
    r^ν₀ * (f w * unrestricted b γ ψ f x w) ≤
      fee G A L Q H E U ν₀ * (‖x-w‖^(γ+ν₀)*f w) +
      (κ/(8*X)^3*r^ν₀)*(beam b (K*r) X (aim r f x) x w - Frozen.loss l ν₀ K r Z x w) := by
  have hX' : 1 ≤ X := by rw [hX]; exact le_add_of_nonneg_right (norm_nonneg _)
  have hA' : 2 ≤ A := by linarith [one_le_mul_of_one_le_of_one_le hX' hK]
  have ha : 1 ≤ A := by linarith
  have hq := ha.trans hc.size
  have hd' : 0 < ‖x-w‖ := (mul_pos (by linarith : 0 < L) hp.radius).trans_le hd
  have hi := mul_le_mul_of_nonneg_right
    (error hg hf hp hb.exponent.1 hγ (by norm_num : (1:ℝ) ≤ 128) hc.prox hq hc.center
      hc.near hc.all hA' hL hd) (hf.nonneg w)
  have hj := mul_le_mul_of_nonneg_left
    (grazing_price hb hg hγ hf hp hc.shifts hc.price hc.size hZ hZ' hX hκ hw hd' hK hA ht)
    (Real.rpow_nonneg hp.radius.le ν₀)
  have hk := shift_scale hp.radius hd' ha (zero_lt_one.trans_le hq) hb.exponent.1
    (hf.nonneg w) hc.price (zero_le_one.trans hg.size) γ
  unfold fee
  linarith only [hi,hj,hk]

end InteriorTrace
end Kato
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
