import FengWangKac.BoltzmannHSEaiTranslate

/-! # Pointwise angular cost of replacing a jump by its frozen translation -/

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

theorem frozen_error_aux (hγ : γ ∈ Icc (-3:ℝ) 0) (hr : 0 < r)
    (hd : 0 < d) (hs : d/4 ≤ s) (ht : |s-d| ≤ 8*A*r)
    (h : |t-z₀| ≤ 80*A*θ) (hz : |z₀| ≤ d*θ/r) :
    |s^γ*t - d^γ*z₀| ≤ 11264*A*d^γ*θ := by
  have ha := comparable_power hγ hd hs
  have hb := (comparable_deriv hγ hd hs).trans (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [show s^γ*t - d^γ*z₀ = s^γ*(t-z₀)+(s^γ-d^γ)*z₀ by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ s) γ)]
  have hh := (abs_nonneg _).trans hb
  exact (add_le_add (mul_le_mul ha h (abs_nonneg _) (by positivity))
    (mul_le_mul hb hz (abs_nonneg _) hh)).trans_eq (by field_simp; ring)

theorem frozen_error (hp : Probe r ψ) (hγ : γ ∈ Icc (-3:ℝ) 0)
    (hA : 1 ≤ A) (hd : 16*A*r ≤ ‖x-w‖)
    (hv : v ∈ closedBall x (8*A*r))
    (he : ‖shift (v,w) σ₀ - shift (x,w) σ‖ ≤ 5*‖v-x‖*bend (incoming (x,w)) σ) :
    |swing γ ψ x (v,w) σ₀ - frozen γ ψ x w v σ| ≤
      11264*A*‖x-w‖^γ*bend (incoming (x,w)) σ := by
  have hr := hp.radius
  have hd' : 0 < ‖x-w‖ := (show 0 < 16*A*r by positivity).trans_le hd
  rw [mem_closedBall,dist_eq_norm] at hv
  have hn := bend_nn (incoming (x,w)) σ
  rw [swing_eq,frozen]
  change |speed (v,w)^γ*(kick ψ x v (shift (v,w) σ₀)) - ‖x-w‖^γ*kick ψ x v (shift (x,w) σ)| ≤ _
  refine frozen_error_aux hγ hr hd' (speed_near (by linarith))
    ((speed_gap v w x).trans hv) ?_ ?_
  · refine (kick_lip hp _ _ _ _).trans ?_
    rw [div_le_iff₀ hr]
    linarith only [he,mul_le_mul_of_nonneg_right hv hn]
  refine (kick_le hp _ _ _).trans (div_le_div_of_nonneg_right ?_ hr.le)
  have hz : ‖shift (x,w) σ‖ ≤ ‖x-w‖/2 * bend (incoming (x,w)) σ := bend_shift _ _
  linarith

theorem brief_error (hp : Probe r ψ) (hγ : γ ∈ Icc (-3:ℝ) 0)
    (hA : 1 ≤ A) (hd : 16*A*r ≤ ‖x-w‖)
    (ht : bend (incoming (v,w)) σ₀ = bend (incoming (x,w)) σ)
    (he : ‖shift (v,w) σ₀ - shift (x,w) σ‖ ≤ 5*‖v-x‖*bend (incoming (x,w)) σ)
    (b : Angular) :
    |brief b (incoming (x,w)) (A*r/‖x-w‖) σ *
      (swing γ ψ x (v,w) σ₀ - frozen γ ψ x w v σ)| ≤
      (closedBall x (8*A*r)).indicator (fun _ => 11264*A*‖x-w‖^γ) v *
        (brief b (incoming (x,w)) (A*r/‖x-w‖) σ * bend (incoming (x,w)) σ) := by
  rw [abs_mul,abs_of_nonneg (brief_nn _ _ _ _)]
  by_cases hv : v ∈ closedBall x (8*A*r)
  · rw [indicator_of_mem hv,mul_left_comm (11264*A*‖x-w‖^γ)]
    exact mul_le_mul_of_nonneg_left (frozen_error hp hγ hA hd hv he) (brief_nn _ _ _ _)
  rw [indicator_of_notMem hv,zero_mul]
  by_cases hz : brief b (incoming (x,w)) (A*r/‖x-w‖) σ = 0
  · rw [hz,zero_mul]
  have hh : A*r ≤ ‖x-w‖ := by linarith [mul_nonneg (zero_le_one.trans hA) hp.radius.le]
  rw [frozen_zero hp hA hh (brief_of_ne hz).1 ht hv γ,sub_self,abs_zero,mul_zero]

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
