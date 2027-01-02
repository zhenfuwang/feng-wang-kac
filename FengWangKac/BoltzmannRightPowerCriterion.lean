import FengWangKac.BoltzmannRightPowerTest

/-! # Pointwise regularity at the endpoint of the space and time potential tradeoff -/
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
namespace RightPower
open RightEnd
variable {b₁ b₂ R₁ R₂ K₂ : ℝ}
open LocalMass.Interior CriticalBand Sharp.Rosenthal CapMass Partial
open MassTime (radius_pos radius_one twice)
variable {Z₁ : ℝ → ℝ} {k : ℕ} {A₂ A₃ K₁ α₁ V₀ : ℝ}

theorem Test.regular (h : Test u s (κ+ν₀-ν₀*q) q) (hl : S.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D) (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ)
    (hq : q ∈ Ioc (0:ℝ) 1) (hs : 0 < s) :
    LocallyBounded u s := by
  by_contra hbad
  obtain ⟨τ,hτ,Z,hz,hi,hZ,h⟩ := h
  obtain ⟨p,hp,hh⟩ := RightPower.divergence hl hb he hk hq
  obtain ⟨c,hc,hc'⟩ := hh τ hτ
  obtain ⟨n,hn,h₁⟩ := ((h p hp c hc).and_eventually (hc' s hs hbad)).exists
  have ha : 0 < κ+ν₀-ν₀*q := by
    linarith only [hk,mul_le_of_le_one_right hb.exponent.1.le hq.2]
  exact (h₁ Z hz hi (hZ.mass hl hs.le ha)).not_ge hn

theorem criterion (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hq : q ∈ Ioo (0:ℝ) 1) (hs : 0 < s) :
    Test u s (κ+ν₀-ν₀*q) q ↔ LocallyBounded u s := by
  refine ⟨fun h => h.regular hl hb he hk ⟨hq.1,hq.2.le⟩ hs,fun h => ?_⟩
  have ha : κ+ν₀-ν₀*q-2 ∈ Ioo (0:ℝ) 1 := by
    constructor
    · linarith only [hk,mul_lt_of_lt_one_right hb.exponent.1 hq.2]
    linarith only [he,S.soft.1,mul_pos hb.exponent.1 hq.1]
  have hh := regular_test hl hs h ha hq.2
  rwa [show (2:ℝ)+(κ+ν₀-ν₀*q-2)=κ+ν₀-ν₀*q by ring] at hh

theorem endpoint_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hσ : 0 < -2-γ-ν₀) (hσ' : -2-γ-ν₀ < ν₀) (hs : 0 < s) :
    Test u s (2+ν₀) ((-2-γ-ν₀)/ν₀) ↔ LocallyBounded u s := by
  have hν := hb.exponent.1
  have hq : (-2-γ-ν₀)/ν₀ ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos hσ hν,(div_lt_one hν).mpr hσ'⟩
  have he : -(γ+ν₀)+ν₀-ν₀*((-2-γ-ν₀)/ν₀) = 2+ν₀ := by rw [mul_div_cancel₀ _ hν.ne']; ring
  rw [← he]
  exact criterion hl hb rfl (by linarith) hq hs

end RightPower
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
