import FengWangKac.BoltzmannHSEamGain

/-! # Control of the signed test for a wide-angle event -/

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

theorem loss_bound (hp : Probe r ψ) (hd : 32*r ≤ ‖x-w‖) (hγ : γ ∈ Icc (-3:ℝ) 0)
    (X s : ℝ) (v : Velocity) (b : Angular) (σ : Direction) :
    gate X x * (wide b (incoming (x,w)) s σ * speed (v,w)^γ) * |ψ (v-x)| ≤
      64*‖x-w‖^γ * shieldLoss X r x v * wide b (incoming (x,w)) s σ := by
  have hr := hp.radius
  by_cases hv : v ∈ closedBall x (2*r)
  · rw [shieldLoss,indicator_of_mem hv]
    rw [mem_closedBall,dist_eq_norm] at hv
    have hh := comparable_power hγ (by linarith : 0 < ‖x-w‖)
      (speed_near (by linarith : ‖v-x‖ ≤ ‖x-w‖/2))
    refine (mul_le_of_le_one_right (mul_nonneg (gate_nn _ _)
      (mul_nonneg (wide_nn _ _ _ _) (Real.rpow_nonneg (speed_nonneg _) _))) (hp.bound _)).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
      (wide_nn b (incoming (x,w)) s σ)) (gate_nn X x)).trans_eq (by ring)
  rw [shieldLoss,indicator_of_notMem hv]
  rw [mem_closedBall,dist_eq_norm] at hv
  rw [hp.zero _ (le_of_not_ge hv),abs_zero,mul_zero,mul_zero,zero_mul]

theorem wide_bound (hb : Charges b ν₀ G) (hp : Probe r ψ)
    (hd : 32*r ≤ ‖x-w‖) (hγ : γ ∈ Icc (-3:ℝ) 0)
    {U : Orthogonal} (hU : U (incoming (x,w)) = (incoming (v,w):Velocity))
    (hV : U (incoming (v,w)) = (incoming (x,w):Velocity))
    (hk : b (dot (incoming (x,w)) σ)*bend (incoming (x,w)) σ^3 ≤ G)
    {E : Set Direction} (he : Target x w v r σ → 0 ≤ dot (incoming (x,w)) σ →
      σ ∈ E ∧ v ∈ sheet x w r) (X s : ℝ) :
    gate X x * (major b s (v,w) (turn U σ) * swing γ ψ x (v,w) (turn U σ)) ≤
      512*‖x-w‖^γ * arrival b X r s x w v σ +
        (sheet x w r).indicator (fun _ => spill G γ ‖x-w‖) v * E.indicator (fun _ => (1:ℝ)) σ +
      64*‖x-w‖^γ * shieldLoss X r x v * wide b (incoming (x,w)) s σ := by
  have h₁ := gain_bound hb hp hd hγ hU hV hk he X s
  have h₂ := loss_bound hp hd hγ X s v b σ
  have h₃ : major b s (v,w) (turn U σ) = wide b (incoming (x,w)) s σ := by
    simp only [major,wide,bend,dot_turn U hU]
  rw [h₃,swing,move]
  refine le_trans ?_ (add_le_add h₁ h₂)
  change gate X x * (_ * (_ * (gain ψ x (v,w) (turn U σ)-ψ (v-x)))) ≤ _
  rw [← mul_add,← mul_assoc (wide _ _ _ _),← mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_sub _ _))
    (mul_nonneg (gate_nn _ _) (mul_nonneg (wide_nn _ _ _ _) (Real.rpow_nonneg (speed_nonneg _) _)))

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
