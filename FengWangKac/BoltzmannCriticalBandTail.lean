import FengWangKac.BoltzmannCriticalBandHit
import FengWangKac.BoltzmannBalanceTailGrowth

/-! # Integrating the narrow return set against the superlevel excess -/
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

open Superlevel

def packet (b : Angular) (s r : ℝ) (x w : Velocity) (g : Velocity → ℝ) (p : Velocity × Direction) :=
  g p.1 * hit b s r x w p.1 p.2

theorem packet_meas (hm : Measurable g) (hr : 0 < r) (b : Angular) (s : ℝ) (x w : Velocity) :
    Measurable (packet b s r x w g) :=
  (hm.comp measurable_fst).mul (((ribbon_meas _ _ _).comp measurable_snd).mul
    ((CapMass.probe_cap hr).cont.measurable.comp
      (measurable_fst.sub (measurable_const.sub ((shift_meas _).comp measurable_snd)))))

theorem packet_estimate (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hm : Measurable g) (hn : ∀ v, 0 ≤ g v) (hi : Expected volume g Z)
    (hs : 0 < s) (hu : 2*s ≤ 1) (hd : 0 < ‖x-w‖) (hr : 0 < r) :
    Expected (volume.prod surface) (packet b s r x w g)
      (D*s^(-1-ν₀)*(32*r/‖x-w‖)*Z) := by
  have hD := hb.upper_pos
  let C := D*s^(-1-ν₀)*(32*r/‖x-w‖)
  refine Fisher.Temporal.joint (packet_meas hm hr b s x w)
    (fun p => mul_nonneg (hn _) (hit_nn _ _ _ _ _ _ _)) (hi.scale
      (show 0 ≤ C by unfold C; positivity)) (ae_of_all _ fun v => ?_)
  exact ((hit_price hb hg hs hu hd hr v).scale (hn v)).trans (mul_comm _ _).le

theorem sample_packet (b : Angular) (s r : ℝ) (x w : Velocity) (g : Velocity → ℝ)
    (σ : Direction) :
    (∫ v, packet b s r x w g (v,σ)) =
      ribbon b (incoming (x,w)) s σ * sample (CapMass.cap r) g (x-shift (x,w) σ) := by
  rw [sample,← integral_const_mul]
  exact integral_congr_ae <| ae_of_all _ fun v => by unfold packet hit; ring

theorem spread (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hf : Density f) (hM : 0 < M) (hs : 0 < s) (hu : 2*s ≤ 1)
    (hd : 0 < ‖x-w‖) (hr : 0 < r) :
    Expected surface (fun σ => ribbon b (incoming (x,w)) s σ *
      sample (CapMass.cap r) (Superlevel.excess M f) (x-shift (x,w) σ))
      (D*s^(-1-ν₀)*(32*r/‖x-w‖)*Superlevel.tail M f) := by
  have hm : Measurable (Superlevel.excess M f) := (hf.measurable.sub measurable_const).max measurable_const
  have hi := packet_estimate hb hg hm (Superlevel.excess_nn _ _)
    (show Expected volume (Superlevel.excess M f) (Superlevel.tail M f) from ⟨Superlevel.excess_int hf hM.le,le_rfl⟩)
    hs hu hd hr
  rw [show (fun σ => ribbon b (incoming (x,w)) s σ *
      sample (CapMass.cap r) (Superlevel.excess M f) (x-shift (x,w) σ)) =
    (fun σ => ∫ v, packet b s r x w (Superlevel.excess M f) (v,σ)) from
    funext (fun σ => (sample_packet _ _ _ _ _ _ σ).symm)]
  exact ⟨hi.integrable.integral_prod_right,(integral_prod_symm _ hi.integrable).symm.trans_le hi.le⟩

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
