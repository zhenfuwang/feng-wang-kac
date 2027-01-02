import FengWangKac.BoltzmannTransverseDecayGeometry

/-! # Control of the grazing return without truncating the density -/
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
namespace TransverseDecay
open FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}
variable {Ω : Set Velocity} {M₃ c₃ G₃ l₃ A₃ : ℝ}
open RibbonPatch (plate packet_bound)
open CriticalBand (packet sample_packet)

theorem incoming_bound (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hf : Density f) (hu : 2*s ≤ 1)
    (hd : 0 < ‖x-w‖) (hr : 0 < r) (hj : 1 ≤ J) (he : s = J*r/‖x-w‖)
    (hd' : J^2*r ≤ ‖x-w‖)
    (hz : (∫ v in plate x (incoming (x,w)) J r, f v) ≤ Z) :
    Expected surface (fun σ => ribbon b (incoming (x,w)) s σ *
      sample (CapMass.cap r) f (x-shift (x,w) σ))
      (s^(-ν₀)*(D*512/J^2)*Z) := by
  have hi := packet_bound hb hg hf.measurable hf.nonneg hf.integrable hd hr hj he hu hd' hz
  rw [show (fun σ => ribbon b (incoming (x,w)) s σ *
      sample (CapMass.cap r) f (x-shift (x,w) σ)) =
    (fun σ => ∫ v, packet b s r x w f (v,σ)) from
    funext (fun σ => (sample_packet _ _ _ _ _ _ σ).symm)]
  exact ⟨hi.integrable.integral_prod_right,(integral_prod_symm _ hi.integrable).symm.trans_le hi.le⟩

theorem release (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hf : Density f) (hp : Probe r (CapMass.cap r)) (hZ : Z = sample (CapMass.cap r) f x) (hZ' : 0 ≤ Z)
    (hX : 1 ≤ X) (hM : 1 ≤ M) (hK : M^2 ≤ K)
    (hd : 0 < ‖x-w‖) (hlo : X/M ≤ ‖x-w‖) (hhi : ‖x-w‖ ≤ M*X)
    (hd' : (X*K)^2*r ≤ ‖x-w‖) (ht : 2*(K/M*r) ≤ 1) :
    (∫ σ, ribbon b (incoming (x,w)) (K/M*r) σ * LocalMass.step (1+‖x‖) (CapMass.cap r) f x w σ ∂surface) ≤
      (K/M*r)^(-ν₀) * Transverse.excess f x K X r M D l ν₀ Z w := by
  have hr := hp.radius
  have hk := (one_le_pow₀ hM (n := 2)).trans hK
  let J := K/M*‖x-w‖
  let s := K/M*r
  let e := incoming (x,w)
  obtain ⟨hj,hj₁,hj₂⟩ := windows hM hX hK hlo hhi
  have hs : 0 < s := by unfold s; positivity
  have he : s = J*r/‖x-w‖ := by unfold J s; field_simp
  have hjd : J^2*r ≤ ‖x-w‖ := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hj₂ 2) hr.le).trans hd'
  have hz := Transverse.section_le hf (one_le_mul_of_one_le_of_one_le hX hk) hr hj₂ x w
  have hi := incoming_bound hb hg hf ht hd hr hj₁ he hjd hz
  have hn := (integral_nonneg hf.nonneg).trans hz
  have hm := (ribbon_bound hg e hs).integrable.mul_const Z
  have ha := angular_price hM hX hk hj hb.upper_pos
  unfold Transverse.excess
  rw [mul_sub,← mul_assoc,← mul_assoc,mul_comm (s^(-ν₀)) (bandFloor l ν₀)]
  refine le_trans ?_ (sub_le_sub (hi.le.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha (by positivity)) hn))
    (mul_le_mul_of_nonneg_right (band_lower hb hs ht e) hZ'))
  rw [← integral_mul_const,← integral_sub hi.integrable hm]
  refine le_of_eq (integral_congr_ae (Eventually.of_forall fun σ => ?_))
  simp only [LocalMass.step,gate_unit,one_mul,mul_sub,hZ,s,e]

end TransverseDecay
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
