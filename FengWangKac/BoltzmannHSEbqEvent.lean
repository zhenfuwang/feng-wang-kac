import FengWangKac.BoltzmannHSEbqScreen

/-! # Reflected event estimate with no spatial weight -/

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

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior


namespace Bootstrap

variable {j j₀ : Direction → ℝ}

open scoped Classical
theorem screen_swing (hp : Probe r ψ) (hd : 32*r ≤ ‖x-w‖) (hγ : γ ∈ Icc (-3:ℝ) 0)
    {U : Orthogonal} (hU : U (incoming (x,w)) = (incoming (v,w):Velocity))
    (hV : U (incoming (v,w)) = (incoming (x,w):Velocity))
    (ha : 0 ≤ dot (incoming (x,w)) σ) :
    |swing γ ψ x (v,w) (turn U σ)| ≤ 64*‖x-w‖^γ * screen r x w σ v := by
  have hr := hp.radius
  have hd' : 0 < ‖x-w‖ := by linarith
  have hn := Real.rpow_nonneg (speed_nonneg (v,w)) γ
  rw [swing,move,abs_mul,abs_of_nonneg hn,screen,mul_add]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hn).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · by_cases ht : Target x w v r σ
    · rw [if_pos (ht.ball ha hr),mul_one]
      exact (mul_le_of_le_one_right hn (hp.bound _)).trans
        (comparable_power hγ hd' (ht.ratio ha hr (by linarith)).1)
    rw [target_iff hU hV] at ht
    rw [gain,hp.zero _ (le_of_not_ge ht),abs_zero,mul_zero]
    split <;> positivity
  by_cases hv : v ∈ closedBall x (2*r)
  · rw [if_pos hv,mul_one]
    rw [mem_closedBall,dist_eq_norm] at hv
    exact (mul_le_of_le_one_right hn (hp.bound _)).trans
      (comparable_power hγ hd' (speed_near (by linarith : ‖v-x‖ ≤ ‖x-w‖/2)))
  rw [if_neg hv]
  rw [mem_closedBall,dist_eq_norm] at hv
  rw [hp.zero _ (le_of_not_ge hv),abs_zero,mul_zero,mul_zero]

theorem screen_channel (hp : Probe r ψ) (hd : 32*r ≤ ‖x-w‖) (hγ : γ ∈ Icc (-3:ℝ) 0)
    {U : Orthogonal} (hU : U (incoming (x,w)) = (incoming (v,w):Velocity))
    (hV : U (incoming (v,w)) = (incoming (x,w):Velocity))
    (hj : Integrable j surface) (hj' : ∀ σ, |j₀ σ| = j σ)
    (ha : ∀ σ, j₀ σ ≠ 0 → 0 ≤ dot (incoming (x,w)) σ)
    (hi : Integrable (fun σ => j₀ σ * swing γ ψ x (v,w) (turn U σ)) surface) :
    |∫ σ, j₀ σ * swing γ ψ x (v,w) (turn U σ) ∂surface| ≤
      64*‖x-w‖^γ * channel r x w j v := by
  have hn (σ) : 0 ≤ j σ := (hj' σ) ▸ abs_nonneg _
  have hm := channel_int hn hj r x w v
  rw [channel,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono hi.abs (hm.const_mul _) fun σ => ?_)
  simp only [abs_mul,hj']
  by_cases hz : j₀ σ = 0
  · have he : j σ = 0 := by rw [← hj',hz,abs_zero]
    simp [he]
  rw [mul_left_comm (64*_)]
  exact mul_le_mul_of_nonneg_left (screen_swing hp hd hγ hU hV (ha σ hz)) (hn _)

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
