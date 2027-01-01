import FengWangKac.BoltzmannCriticalBandStrip

/-! # Gaussian damping paid with pressure only at the peak -/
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

open CapMass

theorem local_far (hw : Watch f x r R Q E U)
    (hi : Integrable (test f x r) (full b γ).law) (hf : Density f)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hν : ν₀ < 1) (hγ : VerySoft γ) (hk : 0 < κ) (he : κ = -(γ+ν₀))
    (hc : 0 < c₀) (hF : LowerBall f c₀) (hP : pressure f (R*r) κ x ≤ P)
    (h : Geometry Y R K A L Q) (hr : 0 < r) (hu : 16*L*r ≤ 1)
    (hY : 1+‖x‖ ≤ Y) (hx : Peak n (Q*r) r y f x) (hs : Slope n C) :
    r^ν₀ * CapMass.drift b γ f x r (localPairs x L r)ᶜ +
      rate c₀ l ν₀ Y * K^(-ν₀) * sample (CapMass.cap r) f x ≤
      fee G A L Q (C*E) E U ν₀ * P + c₀/8^3*G*blurCharge * K^(-3-ν₀) * (2*E) := by
  have hR := h.radius
  have hq := zero_lt_one.trans_le h.wide
  have ha := mul_pos (zero_lt_one.trans_le hR) hr
  have hX : 0 < 1+‖x‖ := by positivity
  have hK := zero_lt_one.trans_le h.band
  have hm := mul_le_mul_of_nonneg_right hY hK.le
  have h₁ := hw.allowance (A := A) hf hr hR
    (by linarith [h.enlarge,h.window,one_le_mul_of_one_le_of_one_le h.base h.band]) (by linarith [h.spread,h.shift,h.cover]) hx hs
  have h₂ := (returned hf ha (x := x) (s := 32*(1+‖x‖)*K*r) (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [h.enlarge]) hr.le)).trans
      (mul_le_mul_of_nonneg_left (hw.local_cap x (by rw [sub_self,norm_zero]; positivity))
        (by norm_num))
  have ht := exterior hf hk ha (mul_le_mul_of_nonneg_right
    (show R ≤ L by linarith [h.cover,h.window,h.spread]) hr.le) x
  have hz := CapMass.cap_nonneg hf r x
  have hf' := InteriorTrace.far hb hg hν hc hγ hf (probe_cap hr) rfl hz rfl hF
    h₁ h.band (by linarith [h.enlarge,h.window]) h.spread hu h₂
      ((outer_eq he f x _).trans_le (ht.le.trans hP)) hi
  have hn := negative_pos hb.lower_pos ν₀
  have hh := div_le_div_of_nonneg_left (show 0 ≤ c₀/8^3*negative l ν₀ by positivity)
    (pow_pos hX 3) (pow_le_pow_left₀ hX.le hY 3)
  rw [far_eq hi L]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ K^(-ν₀))) hz)).trans hf'

theorem local_motion (hw : Watch f x r R Q (E*r^κ) (U*r^κ))
    (hi : Integrable (test f x r) (full b γ).law) (hf : Density f)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hν : ν₀ < 1) (hγ : VerySoft γ) (hk : 0 < κ) (he : κ = -(γ+ν₀))
    (hc : 0 < c₀) (hF : LowerBall f c₀) (hP : pressure f (R*r) κ x ≤ P)
    (h : Geometry Y R K A L Q) (hr : 0 < r) (hu : 16*L*r ≤ 1)
    (hY : 1+‖x‖ ≤ Y) (hx : Peak n (Q*r) r y f x) (hs : Slope n C) (h₀ : Tilt n H) :
    r^ν₀ * CapMass.motion b γ f x r +
      rate c₀ l ν₀ Y * K^(-ν₀) * sample (CapMass.cap r) f x ≤
      errorSum (CapMass.nearCost γ G) H C G c₀ P ν₀ L A K Q E U * r^κ := by
  have hn := hw.near hi hf hg hγ h₀ hr h.cover h.radius h.shift hx
  have hp := local_far hw hi hf hb hg hν hγ hk he hc hF hP h hr hu hY hx hs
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

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
