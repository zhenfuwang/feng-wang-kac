import FengWangKac.BoltzmannHSEamCover

/-! # Wide-angle gain controlled by the tapered peak and a slab term -/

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

def shieldLoss (X r : ℝ) (x v : Velocity) :=
  (closedBall x (2*r)).indicator (fun _ => gate X x) v

def sheet (x w : Velocity) (r : ℝ) :=
  slab x (incoming (x,w)) (16*r)

def spill (G γ d : ℝ) := 4096*G*d^γ*d^3

theorem spill_nn (hG : 1 ≤ G) (γ : ℝ) (hd : 0 < d) : 0 ≤ spill G γ d := by
  unfold spill
  positivity

theorem gate_cover (ht : Target x w v r σ) (ha : 0 ≤ dot (incoming (x,w)) σ)
    (hr : 0 < r) (X : ℝ) :
    gate X x ≤ 8 * gainCover X r x w v σ + 64*‖x-w‖^3*bend (incoming (x,w)) σ^3 := by
  rw [gainCover,if_pos (ht.ball ha hr)]
  refine (gate_shift X x (origin x w σ)).trans ?_
  rw [norm_sub_rev x (origin x w σ)]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (origin_gap ha) 3) (by norm_num : (0:ℝ) ≤ 8)).trans_eq
      (by ring))

theorem arrival_bound (ht : Target x w v r σ) (ha : 0 ≤ dot (incoming (x,w)) σ)
    (hr : 0 < r) (hd : 32*r ≤ ‖x-w‖) (hγ : γ ∈ Icc (-3:ℝ) 0)
    (hk : b (dot (incoming (x,w)) σ)*bend (incoming (x,w)) σ^3 ≤ G) (X s : ℝ) :
    gate X x * (wide b (incoming (x,w)) s σ * speed (v,w)^γ) ≤
      512*‖x-w‖^γ * arrival b X r s x w v σ + spill G γ ‖x-w‖ := by
  have hd' : 0 < ‖x-w‖ := by linarith
  have hs := comparable_power hγ hd' (ht.ratio ha hr (by linarith)).1
  have h₀ := wide_nn b (incoming (x,w)) s σ
  have h₁ := (gainCover_mem X r x w v σ).1
  have hh := bend_nn (incoming (x,w)) σ
  have hi := (mul_le_mul_of_nonneg_right (wide_le b (incoming (x,w)) s σ)
    (pow_nonneg hh 3)).trans hk
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs h₀) (gate_nn _ _)).trans ?_
  refine (mul_le_mul_of_nonneg_right (gate_cover ht ha hr X)
    (show 0 ≤ wide b (incoming (x,w)) s σ * (64*‖x-w‖^γ) by positivity)).trans ?_
  unfold arrival spill
  linarith only [mul_le_mul_of_nonneg_right hi
    (show 0 ≤ 4096*‖x-w‖^γ*‖x-w‖^3 by positivity)]

theorem gain_bound (hb : Charges b ν₀ G) (hp : Probe r ψ)
    (hd : 32*r ≤ ‖x-w‖) (hγ : γ ∈ Icc (-3:ℝ) 0)
    {U : Orthogonal} (hU : U (incoming (x,w)) = (incoming (v,w):Velocity))
    (hV : U (incoming (v,w)) = (incoming (x,w):Velocity))
    (hk : b (dot (incoming (x,w)) σ)*bend (incoming (x,w)) σ^3 ≤ G)
    {E : Set Direction} (he : Target x w v r σ → 0 ≤ dot (incoming (x,w)) σ →
      σ ∈ E ∧ v ∈ sheet x w r) (X s : ℝ) :
    gate X x * (wide b (incoming (x,w)) s σ * speed (v,w)^γ) *
      |gain ψ x (v,w) (turn U σ)| ≤
      512*‖x-w‖^γ * arrival b X r s x w v σ +
      (sheet x w r).indicator (fun _ => spill G γ ‖x-w‖) v * E.indicator (fun _ => (1:ℝ)) σ := by
  have hr := hp.radius
  have hd' : 0 < ‖x-w‖ := by linarith
  have h₀ : 0 ≤ 512*‖x-w‖^γ * arrival b X r s x w v σ :=
    mul_nonneg (by positivity) (arrival_nn _ _ _ _ _ _ _ _)
  have h₁ := mul_nonneg
    (show 0 ≤ (sheet x w r).indicator (fun _ => spill G γ ‖x-w‖) v from
      indicator_nonneg (fun _ _ => spill_nn hb.size _ hd') _)
    (show 0 ≤ E.indicator (fun _ => (1:ℝ)) σ from indicator_nonneg (fun _ _ => zero_le_one) _)
  by_cases hz : wide b (incoming (x,w)) s σ = 0
  · rw [hz,zero_mul,mul_zero,zero_mul]
    exact add_nonneg h₀ h₁
  have ha := (hb.folded _ (wide_of_ne hz).2).1
  by_cases ht : Target x w v r σ
  · obtain ⟨hσ,hv⟩ := he ht ha
    rw [indicator_of_mem hv,indicator_of_mem hσ,mul_one]
    refine (mul_le_of_le_one_right (mul_nonneg (gate_nn _ _)
      (mul_nonneg (wide_nn _ _ _ _) (Real.rpow_nonneg (speed_nonneg _) _))) (hp.bound _)).trans ?_
    exact arrival_bound ht ha hr hd hγ hk X s
  rw [target_iff hU hV] at ht
  rw [gain,hp.zero _ (le_of_not_ge ht),abs_zero,mul_zero]
  exact add_nonneg h₀ h₁

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
