import FengWangKac.BoltzmannElasticFloorEstimate
import FengWangKac.BoltzmannHSEctFar

/-! # A localized collision band under a volume fraction bound -/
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
namespace LogMorrey
open Frozen.Portion

theorem part_grazing (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hγ : VerySoft γ) (hf : Density f) (hp : Probe r ψ)
    (hx : ShiftBound ψ f x r Q H) (hH : 0 ≤ H) (hQ : A ≤ Q) (hZ : Z = sample ψ f x) (hZ' : 0 ≤ Z)
    (hX : X = 1+‖x‖) (hκ : 0 < κ)
    (hd : 0 < ‖x-w‖) (hK : 1 ≤ K) (hA : 16*X*K ≤ A) (ht : 2*(K*r) ≤ 1) :
    f w * grazing b γ (A*r/‖x-w‖) ψ f x w ≤
      f w * ‖x-w‖^γ * (H/(Q*r)*‖x-w‖) * (G*(A*r/‖x-w‖)^(1-ν₀)) +
      (κ/(8*X)^3)*(beam b (K*r) X (aim r f x) x w - Portion.removed f κ l ν₀ K r Z x w) := by
  have hX' : 1 ≤ X := by rw [hX]; exact le_add_of_nonneg_right (norm_nonneg _)
  have hr := hp.radius
  have hs : 0 < K*r := by positivity
  have hD : 0 ≤ κ/(8*X)^3 := by positivity

  have ha := (zero_lt_one.trans_le
    (one_le_mul_of_one_le_of_one_le hX' hK))
  have hA' : 0 < A := by linarith
  have hi (D : ℝ) := reserved (γ := γ) (D := D) hg hf hp hx hH (hA'.trans_le hQ) hs
    (show 0 < A*r/‖x-w‖ by positivity) (show ‖x-w‖*(A*r/‖x-w‖) ≤ Q*r by
      rw [mul_div_cancel₀ _ hd.ne']; exact mul_le_mul_of_nonneg_right hQ hr.le)
  by_cases hh : w ∈ good f κ x
  · have h₀ := background_geometry hh.1
    have h₁ : 2*(K*r) ≤ A*r/‖x-w‖ := by
      rw [le_div_iff₀ (zero_lt_one.trans_le h₀.2.1)]
      have h₂ : ‖x-w‖ ≤ 8*X := by rw [hX]; exact h₀.2.2
      linarith only [mul_le_mul_of_nonneg_left h₂ hs.le,mul_le_mul_of_nonneg_right hA hr.le]
    have h₃ : Portion.removed f κ l ν₀ K r Z x w = Frozen.loss l ν₀ K r Z x w := by
      rw [Portion.removed,Frozen.loss,indicator_of_mem hh,indicator_of_mem hh.1]
    rw [h₃]
    exact (hi _ hD (background_weight hh.1 hX hκ hγ (fun _ => hh.2)) (Or.inr h₁)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (release hb hg hf hp hZ hZ' hh.1 hX hs ht) hD))
  rw [Portion.removed,indicator_of_notMem hh,sub_zero]
  refine (hi 0 le_rfl (mul_nonneg (hf.nonneg w) (by positivity)) (Or.inl rfl)).trans ?_
  rw [zero_mul,add_zero]
  exact le_add_of_nonneg_right
    (mul_nonneg hD (beam_nn (fun _ => (aim_mem hf _ _ _).1) _ _ _ _ _))

theorem part_bound (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hγ : VerySoft γ) (hf : Density f) (hp : Probe r ψ)
    (hZ : Z = sample ψ f x) (hZ' : 0 ≤ Z)
    (hX : X = 1+‖x‖) (hκ : 0 < κ)
    (hc : Allowance ψ f x r A Q H E U)
    (hK : 1 ≤ K) (hA : 16*X*K ≤ A) (hL : 16*A ≤ L) (ht : 2*(K*r) ≤ 1)
    (hd : L*r ≤ ‖x-w‖) :
    r^ν₀ * (f w * unrestricted b γ ψ f x w) ≤
      fee G A L Q H E U ν₀ * (‖x-w‖^(γ+ν₀)*f w) +
      (κ/(8*X)^3*r^ν₀)*(beam b (K*r) X (aim r f x) x w - Portion.removed f κ l ν₀ K r Z x w) := by
  have hX' : 1 ≤ X := by rw [hX]; exact le_add_of_nonneg_right (norm_nonneg _)
  have hA' : 2 ≤ A := by linarith [one_le_mul_of_one_le_of_one_le hX' hK]
  have ha : 1 ≤ A := by linarith
  have hq := ha.trans hc.size
  have hd' : 0 < ‖x-w‖ := (mul_pos (by linarith : 0 < L) hp.radius).trans_le hd
  have hi := mul_le_mul_of_nonneg_right
    (error hg hf hp hb.exponent.1 hγ (by norm_num : (1:ℝ) ≤ 128) hc.prox hq hc.center
      hc.near hc.all hA' hL hd) (hf.nonneg w)
  have hj := mul_le_mul_of_nonneg_left
    (part_grazing hb hg hγ hf hp hc.shifts hc.price hc.size hZ hZ' hX hκ hd' hK hA ht)
    (Real.rpow_nonneg hp.radius.le ν₀)
  have hk := shift_scale hp.radius hd' ha (zero_lt_one.trans_le hq) hb.exponent.1
    (hf.nonneg w) hc.price (zero_le_one.trans hg.size) γ
  unfold fee
  linarith only [hi,hj,hk]

end LogMorrey
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
