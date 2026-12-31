import FengWangKac.BoltzmannHSEbqPulse

/-! # Far-velocity events lie above both angular thresholds -/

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
namespace Switch

theorem far_target (hs : Switch K A L r ‖x-w‖ d₀) (hv : 1 ≤ ‖v-x‖)
    (ha : 0 ≤ dot (incoming (x,w)) σ) (ht : Target x w v r σ) :
    1/16 ≤ ‖x-w‖ ∧ 1/4 ≤ ‖x-w‖ * bend (incoming (x,w)) σ := by
  have hh := ht.ball ha hs.positive
  rw [mem_closedBall,dist_eq_norm] at hh
  have h₁ := (norm_sub_le_norm_sub_add_norm_sub v (origin x w σ) x).trans
    (add_le_add hh (origin_gap ha))
  have h₂ : r ≤ 1/64 := by linarith [hs.small,hs.unit,
    mul_le_mul_of_nonneg_right hs.distant hs.positive.le,hs.positive]
  have h₃ : bend (incoming (x,w)) σ ≤ 4 := (arccos_le_pi _).trans pi_le_four
  exact ⟨by linarith [mul_le_mul_of_nonneg_left h₃ (norm_nonneg (x-w))],by linarith⟩

theorem far_event {U : Orthogonal}
    (hU : U (incoming (x,w)) = (incoming (v,w):Velocity))
    (hV : U (incoming (v,w)) = (incoming (x,w):Velocity))
    (hs : Switch K A L r ‖x-w‖ d₀) (hp : Probe r ψ) (hv : 1 ≤ ‖v-x‖)
    (hn : swing γ ψ x (v,w) (turn U σ) ≠ 0) :
    Target x w v r σ := by
  by_contra ht
  rw [target_iff hU hV] at ht
  have hr : 2*r ≤ ‖v-x‖ := by linarith [hs.short,hs.unit]
  exact hn (by rw [swing,move,gain,hp.zero _ (le_of_not_ge ht),hp.zero _ hr,sub_zero,mul_zero])

theorem far_pulse (hs : Switch K A L r ‖x-w‖ d₀) (hb : b.Folded)
    (hp : Probe r ψ) (hv : 1 ≤ ‖v-x‖) (γ : ℝ) :
    pulse b L A r ‖x-w‖ γ ψ x v w = pulse b L A r d₀ γ ψ x v w := by
  obtain ⟨U,hU,hV⟩ := swap_axes (incoming (x,w)) (incoming (v,w))
  rw [pulse_turn hU,pulse_turn hU]
  apply integral_congr_ae
  filter_upwards with σ
  by_cases hz : b (dot (incoming (x,w)) σ) = 0
  · simp [opened,wide,hz]
  by_cases hn : swing γ ψ x (v,w) (turn U σ) = 0
  · simp [hn]
  have ht := hs.far_event hU hV hp hv hn
  have hh := hs.far_target hv (hb _ hz).1 ht
  have he := hs.zero_discrepancy hh.1
    ((by norm_num : (1:ℝ)/8 ≤ 1/4).trans hh.2) b
  rw [he.1,he.2]

theorem far_zero (hs : Switch K A L r ‖x-w‖ d₀) (hb : b.Folded)
    (hp : Probe r ψ) (hv : 1 ≤ ‖v-x‖) (hd : ‖x-w‖ < 1/16) (γ : ℝ) :
    pulse b L A r ‖x-w‖ γ ψ x v w = 0 := by
  obtain ⟨U,hU,hV⟩ := swap_axes (incoming (x,w)) (incoming (v,w))
  rw [pulse_turn hU]
  refine integral_eq_zero_of_ae ?_
  filter_upwards with σ
  by_cases hz : b (dot (incoming (x,w)) σ) = 0
  · simp [opened,wide,hz]
  by_cases hn : swing γ ψ x (v,w) (turn U σ) = 0
  · simp [hn]
  exact (not_le.mpr hd (hs.far_target hv (hb _ hz).1 (hs.far_event hU hV hp hv hn)).1).elim

end Switch

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
