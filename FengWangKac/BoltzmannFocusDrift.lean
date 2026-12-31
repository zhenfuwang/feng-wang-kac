import FengWangKac.BoltzmannFocusFar

/-! # Scaling a localized collision inequality by the critical mass -/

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

open CapMass

def errorSum (N H C G c₀ P ν₀ L A K Q E U : ℝ) :=
  N * L^6 * (2*H*E)^2 +
    (fee G A L Q (C*E) E U ν₀ * P + c₀/8^3*G*blurCharge * K^(-3-ν₀) * (2*E))

theorem Watch.motion (hw : Watch f x r R Q (E*r^κ) (U*r^κ))
    (hi : Integrable (test f x r) (full b γ).law) (hf : Density f)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hν : ν₀ < 1) (hγ : VerySoft γ) (hk : 0 < κ) (he : κ = -(γ+ν₀))
    (hc : 0 < c₀) (hF : LowerBall f c₀) (hP : Budget f (R*r) κ P)
    (h : Geometry Y R K A L Q) (hr : 0 < r) (hu : 16*L*r ≤ 1)
    (hY : 1+‖x‖ ≤ Y) (hx : Peak n (Q*r) r y f x) (hs : Slope n C) (h₀ : Tilt n H) :
    r^ν₀ * CapMass.motion b γ f x r +
      rate c₀ l ν₀ Y * K^(-ν₀) * sample (CapMass.cap r) f x ≤
      errorSum (CapMass.nearCost γ G) H C G c₀ P ν₀ L A K Q E U * r^κ := by
  have hn := hw.near hi hf hg hγ h₀ hr h.cover h.radius h.shift hx
  have hp := hw.far hi hf hb hg hν hγ hk he hc hF hP h hr hu hY hx hs
  have hm : r^ν₀*r^γ*r^κ = 1 := by
    rw [← Real.rpow_add hr,← Real.rpow_add hr,show ν₀+γ+κ = 0 by linarith,Real.rpow_zero]
  rw [split_motion hi L,mul_add,add_assoc]
  refine (add_le_add (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hn)
    (Real.rpow_nonneg hr.le _)) hp).trans_eq ?_
  rw [errorSum,add_mul]
  congr 1
  · calc
      _ = CapMass.nearCost γ G * L^6 * (2*H*E)^2 * r^κ * (r^ν₀*r^γ*r^κ) := by ring
      _ = _ := by rw [hm,mul_one]
  · unfold fee
    ring

def speed (d K ν₀ r : ℝ) := d/2*K^(-ν₀)/r^ν₀

theorem above_level (hr : 0 < r) (hk : 0 < K) (hd : 0 < d)
    (hz : ε*r^κ ≤ Z) (he : B ≤ d/2*K^(-ν₀)*ε)
    (hm : r^ν₀ * M + d * K^(-ν₀) * Z ≤ B*r^κ) :
    M ≤ -(speed d K ν₀ r) * Z := by
  have hi := hm.trans (mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hr.le _))
  rw [mul_assoc _ ε] at hi
  have hj := hi.trans (mul_le_mul_of_nonneg_left hz (by positivity))
  refine (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hr ν₀)).mp ?_
  rw [speed,← mul_assoc,← neg_div,mul_div_cancel₀ _ (Real.rpow_pos_of_pos hr ν₀).ne']
  linarith

end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
