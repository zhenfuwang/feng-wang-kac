import FengWangKac.BoltzmannRibbonPatchHit
import FengWangKac.BoltzmannRibbonPatchPlane
import FengWangKac.BoltzmannCriticalBandChoice

/-! # Localizing the collision return to a slab of the deflection radius -/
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

theorem packet_bound (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hm : Measurable g) (hn : ∀ v, 0 ≤ g v) (hi : Integrable g)
    (hd : 0 < ‖x-w‖) (hr : 0 < r) (hj : 1 ≤ J)
    (hs : s = J*r/‖x-w‖) (hu : 2*s ≤ 1)
    (hd' : J^2*r ≤ ‖x-w‖) (hz : (∫ v in plate x (incoming (x,w)) J r, g v) ≤ Z) :
    Expected (volume.prod surface) (packet b s r x w g)
      (s^(-ν₀)*(D*512/J^2)*Z) := by
  have hD := hb.upper_pos
  have hj' := zero_lt_one.trans_le hj
  have hs' : 0 < s := by rw [hs]; positivity
  let I := plate x (incoming (x,w)) J r
  have hi' : Expected volume (I.indicator g) Z :=
    ⟨hi.indicator (plate_meas _ _ _ _),by rw [integral_indicator (plate_meas _ _ _ _)]; exact hz⟩
  have hprice : D*s^(-1-ν₀)*(32*r/‖x-w‖)*(16*r/‖x-w‖/s) = s^(-ν₀)*(D*512/J^2) := by
    rw [return_scale hs' hr hd hj' hs,hs]
    field_simp
    ring
  refine Fisher.Temporal.joint (packet_meas hm hr b s x w)
    (fun p => mul_nonneg (hn _) (hit_nn _ _ _ _ _ _ _)) (hi'.scale
      (show 0 ≤ s^(-ν₀)*(D*512/J^2) by positivity)) (ae_of_all _ fun v => ?_)
  have h := hit_estimate hb hg hs' hu hd hr v
  rw [hprice] at h
  by_cases hv : v ∈ I
  · rw [indicator_of_mem hv]
    exact (h.scale (hn v)).trans (mul_comm _ _).le
  rw [indicator_of_notMem hv,mul_zero]
  have hh (σ : Direction) : hit b s r x w v σ = 0 := by
    refine off hr (fun h' => hv (plate_landing (σ := σ) hd hj hr hd' ?_))
    rwa [← hs]
  exact ⟨(h.scale (hn v)).integrable,by simp [packet,hh]⟩

end RibbonPatch
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
