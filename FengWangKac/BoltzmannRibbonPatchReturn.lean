import FengWangKac.BoltzmannRibbonPatchPacket

/-! # The angular gain depends only on the local excess -/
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

theorem incoming_bound (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hf : Density f) (hM : 0 < M) (hu : 2*s ≤ 1)
    (hd : 0 < ‖x-w‖) (hr : 0 < r) (hj : 1 ≤ J) (he : s = J*r/‖x-w‖)
    (hd' : J^2*r ≤ ‖x-w‖)
    (hz : (∫ v in plate x (incoming (x,w)) J r, Superlevel.excess M f v) ≤ Z) :
    Expected surface (fun σ => ribbon b (incoming (x,w)) s σ *
      sample (CapMass.cap r) (Superlevel.excess M f) (x-shift (x,w) σ))
      (s^(-ν₀)*(D*512/J^2)*Z) := by
  have hm : Measurable (Superlevel.excess M f) := (hf.measurable.sub measurable_const).max measurable_const
  have hi := packet_bound hb hg hm (Superlevel.excess_nn _ _)
    (Superlevel.excess_int hf hM.le) hd hr hj he hu hd' hz
  rw [show (fun σ => ribbon b (incoming (x,w)) s σ *
      sample (CapMass.cap r) (Superlevel.excess M f) (x-shift (x,w) σ)) =
    (fun σ => ∫ v, packet b s r x w (Superlevel.excess M f) (v,σ)) from
    funext (fun σ => (sample_packet _ _ _ _ _ _ σ).symm)]
  exact ⟨hi.integrable.integral_prod_right,(integral_prod_symm _ hi.integrable).symm.trans_le hi.le⟩

theorem gain (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hf : Density f) (hM : 0 < M) (hs : 0 < s) (hu : 2*s ≤ 1)
    (hd : 0 < ‖x-w‖) (hr : 0 < r) (hj : 1 ≤ J) (he : s = J*r/‖x-w‖)
    (hd' : J^2*r ≤ ‖x-w‖)
    (hz : (∫ v in plate x (incoming (x,w)) J r, Superlevel.excess M f v) ≤ Z) :
    (∫ σ, ribbon b (incoming (x,w)) s σ *
      LocalMass.step (1+‖x‖) (CapMass.cap r) f x w σ ∂surface) ≤
    G*s^(-ν₀)*(π*4/3*r^3*M) + s^(-ν₀)*(D*512/J^2)*Z -
      bandFloor l ν₀*s^(-ν₀)*sample (CapMass.cap r) f x := by
  have hi := step_ribbon hg (CapMass.probe_cap hr) hf (1+‖x‖) x w hs
  let e := incoming (x,w)
  have hh := ribbon_bound hg e hs
  have ha := hh.integrable.mul_const (π*4/3*r^3*M)
  have ht := incoming_bound hb hg hf hM hu hd hr hj he hd' hz
  have hz := hh.integrable.mul_const (sample (CapMass.cap r) f x)
  refine (integral_mono hi ((ha.add ht.integrable).sub hz) ?_).trans ?_
  swap
  · simp only [Pi.sub_apply]
    rw [integral_sub (ha.add ht.integrable) hz]
    simp only [Pi.add_apply]
    rw [integral_add ha ht.integrable,
      integral_mul_const,integral_mul_const]
    exact sub_le_sub (add_le_add (mul_le_mul_of_nonneg_right hh.le (by positivity)) ht.le)
      (mul_le_mul_of_nonneg_right (band_lower hb hs hu e) (CapMass.cap_nonneg hf r x))
  intro σ
  simp only [Pi.sub_apply,Pi.add_apply,LocalMass.step,gate_unit,one_mul,mul_sub]
  refine sub_le_sub ?_ le_rfl
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (split_sample hf hM hr _) (ribbon_nn _ _ _ _)

end RibbonPatch
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
