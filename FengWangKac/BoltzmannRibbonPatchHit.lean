import FengWangKac.BoltzmannRibbonPatchLanding

/-! # Two angular powers in the return estimate -/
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
namespace RibbonPatch
open LocalMass.Interior CriticalBand Packets Sharp.Rosenthal
variable {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}

theorem off (hr : 0 < r) (h : σ ∉ landing s r x w v) :
    hit b s r x w v σ = 0 := by
  by_cases hs : bend (incoming (x,w)) σ ∈ Ioc s (2*s)
  · rw [hit,CapMass.cap_zero hr (le_of_not_ge (fun he => h ⟨hs,he⟩)),mul_zero]
  rw [hit,ribbon,if_neg hs,zero_mul]

theorem hit_estimate (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hs : 0 < s) (hu : 2*s ≤ 1) (hd : 0 < ‖x-w‖) (hr : 0 < r) (v : Velocity) :
    Expected surface (hit b s r x w v)
      (D*s^(-1-ν₀)*(32*r/‖x-w‖)*(16*r/‖x-w‖/s)) := by
  let I := landing s r x w v
  let e := incoming (x,w)
  have hI := landing_meas s r x w v
  have hi := (hit_price hb hg hs hu hd hr v).integrable
  have hD := hb.upper_pos
  have ha := area (B := ‖x-v‖) (e := e) (S₁ := I) hb hs hu hd hr
    (fun _ h => lands h) (fun _ h _ h' => diam hd h h')
  have hh : (rays b e).real I ≤ D*s^(-1-ν₀)*(32*r/‖x-w‖)*(16*r/‖x-w‖/s) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top ha).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have he : I.indicator (ribbon b e s) = I.indicator (fun σ => b (dot e σ)) := by
    funext σ
    by_cases h : σ ∈ I
    · rw [indicator_of_mem h,indicator_of_mem h,ribbon,if_pos h.1]
    rw [indicator_of_notMem h,indicator_of_notMem h]
  refine ⟨hi,(integral_mono hi ((ribbon_bound hg e hs).integrable.indicator hI) ?_).trans ?_⟩
  · intro σ
    by_cases h : σ ∈ I
    · rw [indicator_of_mem h,hit]
      exact mul_le_of_le_one_right (ribbon_nn _ _ _ _) (CapMass.cap_mem _ _).2
    rw [indicator_of_notMem h,off hr h]
  rw [he,integral_indicator hI,← rays_real b e hI]
  exact hh

end RibbonPatch
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
