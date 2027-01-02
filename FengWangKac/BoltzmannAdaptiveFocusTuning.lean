import FengWangKac.BoltzmannAdaptiveFocusPoint

/-! # Choose pressure large only after the frequency and the aperture have been fixed -/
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

def Ready (γ G H L K c N ε B κ ν Q Z : ℝ) :=
  16 ≤ Z ∧ 16*16^6 ≤ Z^3 ∧ Q ≤ Z^3 ∧
    B*CriticalBand.factor κ K (ν/6)*(max 1 (K/ε)*Z^3)^(ν/6) ≤ Z^ν/2 ∧
    B*(1+2^κ*(target γ G H L K c N ε+CriticalBand.factor κ K (ν/6)*L^(ν/6))) ≤ Z^ν/2

theorem tune (hν : 0 < ν) (γ G H L K c N ε B κ Q : ℝ) :
    ∃ U ≥ (0:ℝ), ∀ P > U, ∃ Z, Ready γ G H L K c N ε B κ ν Q Z ∧ Z^ν = 1+P := by
  let V := 2*(B*(1+2^κ*(target γ G H L K c N ε+CriticalBand.factor κ K (ν/6)*L^(ν/6))))
  have h : ∀ᶠ Z in atTop, Ready γ G H L K c N ε B κ ν Q Z := by
    filter_upwards [eventually_ge_atTop (16:ℝ),eventually_ge_atTop (16*16^6:ℝ),
      eventually_ge_atTop Q,small_shift hν (le_max_left 1 (K/ε)) B K κ,
      (tendsto_rpow_atTop hν).eventually (eventually_ge_atTop V)]
      with Z hz hz' hQ h₁ h₂
    have h₃ := le_self_pow₀ (show 1 ≤ Z by linarith) (show (3:ℕ) ≠ 0 by decide)
    exact ⟨hz,hz'.trans h₃,hQ.trans h₃,h₁,by unfold V at h₂; linarith only [h₂]⟩
  obtain ⟨U,hU⟩ := eventually_atTop.1 ((eventually_ge_atTop (0:ℝ)).and
    (((tendsto_rpow_atTop (inv_pos.mpr hν)).comp (tendsto_atTop_add_const_left atTop 1
      tendsto_id)).eventually h))
  exact ⟨U,(hU U le_rfl).1,fun P hP => ⟨(1+P)^ν⁻¹,(hU P hP.le).2,
    Real.rpow_inv_rpow (by linarith [(hU P hP.le).1]) hν.ne'⟩⟩

end AdaptiveFocus
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
