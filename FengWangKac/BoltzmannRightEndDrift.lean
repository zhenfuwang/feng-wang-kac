import FengWangKac.BoltzmannTraceLocalLogCriterion
import FengWangKac.BoltzmannMassTimeHold
import FengWangKac.BoltzmannCriticalTraceSum

/-! # A lower bound for cap motion linear in the truncated pressure -/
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
namespace RightEnd
open LocalMass.Interior CriticalBand Sharp.Rosenthal CapMass Partial
open MassTime (radius radius_pos radius_one twice)
variable {Z₁ : ℝ → ℝ} {k : ℕ} {A₂ A₃ K₁ α₁ V₀ : ℝ}

def cost (γ ν G : ℝ) := CapMass.nearCost γ G * 4^6 + 128*CapMass.tailCost γ ν G

theorem cost_nn (hγ : VerySoft γ) (hG : 0 ≤ G) : 0 ≤ cost γ ν₀ G :=
  add_nonneg (mul_nonneg (nearCost_nonneg hγ hG) (by positivity))
    (by unfold CapMass.tailCost; positivity)

theorem motion (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (he : κ = -(γ+ν₀)) (hk : 0 < κ)
    (hG : Charges b ν₀ G) (ht : 0 ≤ t) (hr : 0 < r)
    (hp : Kato.Budget (u t) r κ K) (hx : AtPeak (u t) r x) :
    r^ν₀ * -CapMass.motion b γ (u t) x r ≤ cost γ ν₀ G * K * CapMass.peak (u t) r := by
  have hi := CapMass.test_int hl hb hν ht hr x
  have hd := hl.density _ ht
  have h₁ := scaled_local hi hd hG S.soft hr (le_refl 4) hx he
  have h₂ := outer_integral hi hd hG S.soft hν hr (le_refl 4) hx he
    (hp.outer hd hk hr (by linarith) x)
  have hm := (div_le_iff₀ (by positivity : 0 < r^κ)).mpr (hp.cap hd hk hr le_rfl x)
  have ha := nearCost_nonneg S.soft (zero_le_one.trans hG.size)
  have hl' := (mul_le_mul_of_nonneg_left (neg_le_abs _) (Real.rpow_nonneg hr.le ν₀)).trans
    (h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm
      (by positivity)) (CapMass.cap_nonneg hd r x)))
  rw [split_motion hi 4,neg_add,mul_add,hx.eq]
  exact (add_le_add hl' h₂).trans_eq (by unfold cost; ring)

end RightEnd
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
