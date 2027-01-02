import FengWangKac.BoltzmannAngularPressureFar

/-! # Evolution of localized maxima under the averaged return condition -/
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
namespace AngularPressure
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}

theorem motion (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hγ : VerySoft γ) (hk : 0 < κ) (he : κ = -(γ+ν₀))
    (hm : Mass f κ K) (hw : Combined f x κ L J r (ξ/(D*512)) B)
    (hj : 1 ≤ J) (hξ : ξ = bandFloor l ν₀ * ε/2)
    (hs : Slope n C) (h₀ : Tilt n H) (h : Wide G (C*K) K ν₀ J ξ A L Q c)
    (hr : 0 < r) (hx : Peak n (Q*r) r y f x)
    (hz : ε*r^κ ≤ sample (CapMass.cap r) f x)
    (hi : Integrable (test f x r) (full b γ).law) :
    r^ν₀ * CapMass.motion b γ f x r + c * pressure f (L*r) κ x * r^κ ≤
      (nearCharge γ G H L K + c*K + charge D J ν₀*B)*r^κ := by
  have hL : 4 ≤ L := by linarith [h.large,h.far]
  have hl : 0 < L := by linarith
  have hn := (hm.watch hr x Q).near hi hm.density hg hγ h₀ hr hL le_rfl h.focus hx
  have hg' := AngularPressure.far hb hg hγ hk he hm hw hj hξ hs h hr hx hz hi
  have hm' : r^ν₀*r^γ*r^κ = 1 := by
    rw [← Real.rpow_add hr,← Real.rpow_add hr,show ν₀+γ+κ = 0 by linarith,Real.rpow_zero]
  have ht := mul_le_mul_of_nonneg_left (hm.truncate hk (mul_pos hl hr) x)
    (mul_nonneg h.discount.le (Real.rpow_nonneg hr.le κ))
  have hn' : r^ν₀ * CapMass.drift b γ f x r (localPairs x L r) ≤
      nearCharge γ G H L K*r^κ := by
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hn) (Real.rpow_nonneg hr.le _)).trans_eq ?_
    calc
      _ = nearCharge γ G H L K*r^κ*(r^ν₀*r^γ*r^κ) := by unfold nearCharge; ring
      _ = _ := by rw [hm',mul_one]
  rw [split_motion hi L,mul_add]
  linarith only [hg',ht,hn']

theorem damping_at_peak (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hγ : VerySoft γ) (hk : 0 < κ) (hu : κ ≤ 3) (he : κ = -(γ+ν₀))
    (hm : Mass f κ K) (hw : Combined f x κ L J r (ξ/(D*512)) B)
    (hj : 1 ≤ J) (hξ : ξ = bandFloor l ν₀ * ε/2) (hB : 0 ≤ B) (hε : 0 < ε)
    (hs : Slope n C) (h₀ : Tilt n H) (hn : 3 ≤ n) (h : Wide G (C*K) K ν₀ J ξ A L Q c)
    (hr : 0 < r) (hx : Peak n (Q*r) r y f x)
    (hz : ε*r^κ ≤ maximum n (Q*r) r y f)
    (hi : Integrable (CapMass.test f x r) (full b γ).law) :
    r^ν₀ * (shade n (Q*r) y x * CapMass.motion b γ f x r) +
      CriticalBand.damping c ε K Q * pressure f r κ y * r^κ ≤
      (nearCharge γ G H L K + c*K + charge D J ν₀*B)*r^κ := by
  have hQ : 1 ≤ Q := by linarith [h.large,h.far,h.focus]
  have ha := mul_pos (zero_lt_one.trans_le hQ) hr
  have hz' := shade_pos ha n x y
  rw [hx.eq] at hz
  have h₁ := hz.trans (focused_le hm.density ha n r x y)
  have h₂ : ε/K ≤ shade n (Q*r) y x := by
    rw [div_le_iff₀ hm.pos]
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hr κ)
    rw [mul_assoc]
    exact hz.trans (mul_le_mul_of_nonneg_left (hm.cap hr x) hz'.le)
  have hl : 0 < L := by linarith [h.large,h.far]
  have h₃ := CriticalBand.transfer hm.density hk hu hl hr hQ (by linarith [h.focus]) hn
    h.discount hε hm.pos h₂
  have h₄ := AngularPressure.motion hb hg hγ hk he hm hw hj hξ hs h₀ h hr hx h₁ hi
  have h₅ := nearCharge_nn hγ hg.size H L K
  have h₆ := mul_pos h.discount hm.pos
  have h₇ := charge_nn hb.upper_pos hj ν₀
  refine le_trans ?_ (mul_le_of_le_one_left
    (show 0 ≤ (nearCharge γ G H L K + c*K + charge D J ν₀*B)*r^κ by positivity) (shade_le ha n x y))
  linarith only [mul_le_mul_of_nonneg_left h₄ hz'.le,
    mul_le_mul_of_nonneg_right h₃ (Real.rpow_nonneg hr.le κ)]

end AngularPressure
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
