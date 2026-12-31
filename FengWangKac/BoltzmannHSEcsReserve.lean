import FengWangKac.BoltzmannHSEcsError

/-! # Charging the loss of exact maximality on frozen angular jumps -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ : ℝ}
open Fisher.LocalCap
namespace Kato
namespace InteriorTrace
open Frozen

variable {F₀ : Velocity → ℝ} {Q N₀ B₀ R₀' H₀ θ₀ ξ₀ ν V E E₀ F₁ G₀ U₀ : ℝ}
def ShiftBound (ψ f : Velocity → ℝ) (x : Velocity) (r Q H : ℝ) : Prop :=
  ∀ h, ‖h‖ ≤ Q*r → sample ψ f (x-h) - sample ψ f x ≤ H/(Q*r)*‖h‖

theorem angular_scalar (hl : 0 ≤ L) (hK : K ≤ V*W)
    (hk : 0 ≤ K) (he : W ≠ 0 → Z ≤ L) :
    V*(W*Z) ≤ V*L*W + K*Z := by
  by_cases hw : W = 0
  · rw [hw,mul_zero] at hK
    simp [hw,show K = 0 by linarith]
  have hm := mul_le_mul_of_nonneg_left (he hw) (sub_nonneg.mpr hK)
  linarith only [hm,mul_nonneg hk hl]

theorem reserved (hg : Charges b ν₀ G) (hf : Density f) (hp : Probe r ψ)
    (hx : ShiftBound ψ f x r Q H) (hH : 0 ≤ H) (hQ : 0 < Q)
    (hs : 0 < s) (ht : 0 < t) (ht' : ‖x-w‖*t ≤ Q*r) (hD : 0 ≤ D)
    (hh : D ≤ f w*‖x-w‖^γ) (h₀ : D = 0 ∨ 2*s ≤ t) :
    f w * Frozen.grazing b γ t ψ f x w ≤ f w * ‖x-w‖^γ * (H/(Q*r)*‖x-w‖) * (G*t^(1-ν₀)) +
      D * (∫ σ, ribbon b (incoming (x,w)) s σ * step (1+‖x‖) ψ f x w σ ∂surface) := by
  let e := incoming (x,w)
  let W := f w * ‖x-w‖^γ
  let J := H/(Q*r)*‖x-w‖
  have hr := hp.radius
  have hW : 0 ≤ W := mul_nonneg (hf.nonneg _) (by positivity)
  have hJ : 0 ≤ J := by unfold J; positivity
  have hi := step_short hg hp hf (1+‖x‖) x w ht
  have hj := step_ribbon hg hp hf (1+‖x‖) x w hs
  have hk := (hg.short e ht).scale (mul_nonneg hW hJ)
  rw [Frozen.grazing,← mul_assoc]
  refine le_trans ?_ (add_le_add hk.le le_rfl)
  rw [← integral_const_mul,← integral_const_mul,← integral_add hk.integrable (hj.const_mul D)]
  refine integral_mono (hi.const_mul _) (hk.integrable.add (hj.const_mul _)) (fun σ => ?_)
  change W*(brief b e t σ * step (1+‖x‖) ψ f x w σ) ≤
    W*J*(brief b e t σ*bend e σ) + D*(ribbon b e s σ*step (1+‖x‖) ψ f x w σ)
  rw [show W*J*(brief b e t σ*bend e σ) = W*(J*bend e σ)*brief b e t σ by ring,
    ← mul_assoc D]
  refine angular_scalar (V := W) (W := brief b e t σ) (mul_nonneg hJ (bend_nn _ _)) ?_
    (mul_nonneg hD (ribbon_nn _ _ _ _)) ?_
  · rcases h₀ with h|h
    · rw [h,zero_mul]
      exact mul_nonneg hW (brief_nn _ _ _ _)
    exact mul_le_mul hh (ribbon_brief h _ _ _) (ribbon_nn _ _ _ _) hW
  intro h
  have h₁ := mul_le_mul_of_nonneg_left (brief_of_ne h).1 (norm_nonneg (x-w))
  have h₂ : ‖shift (x,w) σ‖ ≤ ‖x-w‖*bend e σ := by
    refine (bend_shift _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (half_le_self (norm_nonneg _)) (bend_nn _ _)
  rw [step,gate_unit,one_mul]
  refine (hx _ (h₂.trans (h₁.trans ht'))).trans ?_
  rw [show J = H/(Q*r)*‖x-w‖ from rfl,mul_assoc]
  exact mul_le_mul_of_nonneg_left h₂ (by positivity)

end InteriorTrace
end Kato
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
