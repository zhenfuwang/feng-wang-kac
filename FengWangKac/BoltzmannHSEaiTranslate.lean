import FengWangKac.BoltzmannHSEaiSpeed

/-! # Comparison with a velocity-independent translation -/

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

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

def kick (ψ : Velocity → ℝ) (x v z : Velocity) := ψ (v+z-x) - ψ (v-x)

theorem kick_lip (hp : Probe r ψ) (x v z y : Velocity) :
    |kick ψ x v z - kick ψ x v y| ≤ 2*‖z-y‖/r := by
  rw [kick,kick,sub_sub_sub_cancel_right]
  simpa only [sub_sub_sub_cancel_right,add_sub_add_left_eq_sub] using
    hp.lip (v+z-x) (v+y-x)

theorem kick_le (hp : Probe r ψ) (x v z : Velocity) :
    |kick ψ x v z| ≤ 2*‖z‖/r := by
  simpa only [kick,add_zero,sub_self,sub_zero] using kick_lip hp x v z 0

theorem kick_zero (hp : Probe r ψ) (hz : 2*r + ‖z‖ ≤ ‖v-x‖) :
    kick ψ x v z = 0 := by
  have ht := norm_sub_le_norm_sub_add_norm_sub v (v+z) x
  rw [show v-(v+z) = -z by abel,norm_neg] at ht
  rw [kick,hp.zero _ (by linarith : 2*r ≤ ‖v+z-x‖),
    hp.zero _ (by linarith [norm_nonneg z] : 2*r ≤ ‖v-x‖),sub_self]

def frozen (γ : ℝ) (ψ : Velocity → ℝ) (x w v : Velocity) (σ : Direction) :=
  ‖x-w‖^γ * kick ψ x v (shift (x,w) σ)

theorem frozen_le (hp : Probe r ψ) (γ : ℝ) (x w v : Velocity) (σ : Direction) :
    |frozen γ ψ x w v σ| ≤ ‖x-w‖^γ * (‖x-w‖*bend (incoming (x,w)) σ/r) := by
  rw [frozen,abs_mul,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (kick_le hp _ _ _).trans (div_le_div_of_nonneg_right ?_ hp.radius.le)
  linarith only [show ‖shift (x,w) σ‖ ≤ ‖x-w‖/2 * bend (incoming (x,w)) σ
    from bend_shift _ _]

theorem frozen_zero (hp : Probe r ψ) (hA : 1 ≤ A) (hd : A*r ≤ ‖x-w‖)
    (hs : bend (incoming (x,w)) σ ≤ A*r/‖x-w‖)
    (ht : bend (incoming (v,w)) σ₀ = bend (incoming (x,w)) σ)
    (hv : v ∉ closedBall x (8*A*r)) (γ : ℝ) :
    swing γ ψ x (v,w) σ₀ = frozen γ ψ x w v σ := by
  have hr := hp.radius
  have hd' : 0 < ‖x-w‖ := (mul_pos (zero_lt_one.trans_le hA) hr).trans_le hd
  rw [mem_closedBall,dist_eq_norm] at hv
  have ht' := (le_div_iff₀' hd').mp hs
  have hb := hs.trans ((div_le_one hd').mpr hd)
  have hz := bend_shift (v,w) σ₀
  rw [ht] at hz
  have hi := mul_le_mul_of_nonneg_right
    (show speed (v,w) ≤ ‖v-x‖+‖x-w‖ from norm_sub_le_norm_sub_add_norm_sub v x w)
    (bend_nn (incoming (x,w)) σ)
  have hj := mul_le_of_le_one_right (norm_nonneg (v-x)) hb
  have hh := le_mul_of_one_le_left hr.le hA
  have hk : 2*r+‖shift (v,w) σ₀‖ ≤ ‖v-x‖ := by linarith
  have hn : ‖shift (x,w) σ‖ ≤ ‖x-w‖/2 * bend (incoming (x,w)) σ := bend_shift _ _
  have hk' : 2*r+‖shift (x,w) σ‖ ≤ ‖v-x‖ := by linarith
  rw [swing_eq,show ψ (v + shift (v,w) σ₀ - x) - ψ (v-x) = 0 from kick_zero hp hk,
    frozen,kick_zero hp hk',mul_zero,mul_zero]

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
