import FengWangKac.BoltzmannTransverseDecayReturn

/-! # Reserve the transverse damping term in the grazing integral -/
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

theorem part_grazing (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hγ : VerySoft γ) (hf : Density f) (hp : Probe r (CapMass.cap r))
    (hx : ShiftBound (CapMass.cap r) f x r Q H) (hH : 0 ≤ H) (hQ : A ≤ Q) (hZ : Z = sample (CapMass.cap r) f x) (hZ' : 0 ≤ Z)
    (hX : X = 1+‖x‖) (hw : Transverse.Partners f g x X M B₁ j ρ) (hkm : M^2 ≤ K)
    (hd : 0 < ‖x-w‖) (hd' : (X*K)^2*r ≤ ‖x-w‖)
     (hK : 1 ≤ K) (hA : 16*X*K ≤ A) (ht : 2*(K/M*r) ≤ 1) :
    f w * grazing b γ (A*r/‖x-w‖) (CapMass.cap r) f x w ≤
      f w * ‖x-w‖^γ * (H/(Q*r)*‖x-w‖) * (G*(A*r/‖x-w‖)^(1-ν₀)) +
      ((M^3)⁻¹/(8*X)^3)*((K/M*r)^(-ν₀) * (g w * Transverse.excess f x K X r M D l ν₀ Z w)) := by
  have hX' : 1 ≤ X := by rw [hX]; exact le_add_of_nonneg_right (norm_nonneg _)
  have hr := hp.radius
  have hM := hw.radius
  have hs : 0 < K/M*r := by positivity
  have hn := hw.nonneg w
  have hD : 0 ≤ ((M^3)⁻¹/(8*X)^3)*g w := by positivity
  have ha := one_le_mul_of_one_le_of_one_le hX' hK
  have hA' : 0 < A := by linarith
  have hi (D : ℝ) := reserved (γ := γ) (D := D) hg hf hp hx hH (hA'.trans_le hQ) hs
    (show 0 < A*r/‖x-w‖ by positivity) (show ‖x-w‖*(A*r/‖x-w‖) ≤ Q*r by
      rw [mul_div_cancel₀ _ hd.ne']; exact mul_le_mul_of_nonneg_right hQ hr.le)
  rcases hn.eq_or_lt with hw₀ | hw₀
  · simpa only [← hw₀,zero_mul,mul_zero] using
      (hi 0 le_rfl (mul_nonneg (hf.nonneg w) (by positivity)) (Or.inl rfl))
  have hhi := hw.support w hw₀
  have hlo := hw.away w hw₀
  have h₁ : 2*(K/M*r) ≤ A*r/‖x-w‖ := by
    rw [le_div_iff₀ hd]
    have h₂ := (windows hM hX' hkm hlo hhi).2.2
    linarith only [mul_le_mul_of_nonneg_right h₂ hr.le,
      mul_le_mul_of_nonneg_right hA hr.le, show 0 < X*K*r by positivity]
  refine (hi _ hD (partner_weight hγ hM hX' hd hhi hn (hw.minor w))
    (Or.inr h₁)).trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left
    (release hb hg hf hp hZ hZ' hX' hM hkm hd hlo hhi hd' ht) hD).trans_eq (by ring)

theorem part_bound (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hγ : VerySoft γ) (hf : Density f) (hp : Probe r (CapMass.cap r))
    (hZ : Z = sample (CapMass.cap r) f x) (hZ' : 0 ≤ Z)
    (hX : X = 1+‖x‖) (hw : Transverse.Partners f g x X M B₁ j ρ) (hkm : M^2 ≤ K)
    (hc : Allowance (CapMass.cap r) f x r A Q H E U)
    (hK : 1 ≤ K) (hA : 16*X*K ≤ A) (hL : 16*A ≤ L) (h₂ : (X*K)^2 ≤ L) (ht : 2*(K/M*r) ≤ 1)
    (hd : L*r ≤ ‖x-w‖) :
    r^ν₀ * (f w * unrestricted b γ (CapMass.cap r) f x w) ≤
      fee G A L Q H E U ν₀ * (‖x-w‖^(γ+ν₀)*f w) +
      ((M^3)⁻¹/(8*X)^3*r^ν₀)*((K/M*r)^(-ν₀) * (g w * Transverse.excess f x K X r M D l ν₀ Z w)) := by
  have hX' : 1 ≤ X := by rw [hX]; exact le_add_of_nonneg_right (norm_nonneg _)
  have hA' : 2 ≤ A := by linarith [one_le_mul_of_one_le_of_one_le hX' hK]
  have ha : 1 ≤ A := by linarith
  have hq := ha.trans hc.size
  have hd' : 0 < ‖x-w‖ := (mul_pos (by linarith : 0 < L) hp.radius).trans_le hd
  have hi := mul_le_mul_of_nonneg_right
    (error hg hf hp hb.exponent.1 hγ (by norm_num : (1:ℝ) ≤ 128) hc.prox hq hc.center
      hc.near hc.all hA' hL hd) (hf.nonneg w)
  have hj := mul_le_mul_of_nonneg_left
    (part_grazing hb hg hγ hf hp hc.shifts hc.price hc.size hZ hZ' hX hw hkm hd'
      ((mul_le_mul_of_nonneg_right h₂ hp.radius.le).trans hd) hK hA ht)
    (Real.rpow_nonneg hp.radius.le ν₀)
  have hk := shift_scale hp.radius hd' ha (zero_lt_one.trans_le hq) hb.exponent.1
    (hf.nonneg w) hc.price (zero_le_one.trans hg.size) γ
  unfold fee
  linarith only [hi,hj,hk]

end TransverseDecay
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
