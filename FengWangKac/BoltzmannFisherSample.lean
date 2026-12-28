import FengWangKac.BoltzmannFisherTest

/-! # Realizing the score transport by a Haar frame sample -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}

def hit (v : Velocity) (x : Spin) (θ : ℝ) : Event :=
  ((v,(draw v θ x).1),(draw v θ x).2)

theorem hit_before (v : Velocity) (x : Spin) (θ : ℝ) :
    before (hit v x θ) = (v,partner v x) := by
  rw [hit,before,draw_partner]

theorem hit_after (v : Velocity) (hx : 0 < x₃.1) (θ : ℝ) :
    after (hit v x₃ θ) = (post v x₃ θ,other v x₃ θ) :=
  draw_outgoing v θ hx

theorem hit_speed (v : Velocity) (hx : 0 < x₃.1) (θ : ℝ) :
    speed (before (hit v x₃ θ)) = x₃.1 := by
  rw [hit_before]
  change ‖v - (v - spoke x₃ 0)‖ = _
  rw [sub_sub_cancel,spoke_norm,abs_of_pos hx]

theorem hit_incoming (v : Velocity) (hx : 0 < x₃.1) (θ : ℝ) :
    (incoming (before (hit v x₃ θ)) : Velocity) = ray x₃.2 := by
  rw [incoming_eq (by rw [hit_speed v hx]; exact hx.ne'),hit_speed v hx,hit_before]
  change x₃.1⁻¹ • (v - (v - spoke x₃ 0)) = _
  rw [sub_sub_cancel,spoke_ray,inv_smul_smul₀ hx.ne']

theorem hit_outgoing (v : Velocity) (hx : 0 < x₃.1) (θ : ℝ) :
    (incoming (after (hit v x₃ θ)) : Velocity) =
      cos θ • ray x₃.2 + sin θ • side x₃.2 := by
  have hp : speed (hit v x₃ θ).1 ≠ 0 := (hit_speed v hx θ).trans_ne hx.ne'
  rw [after,incoming_outgoing hp]
  change frameMap x₃.2 (Boltzmann.circle θ) = _
  rw [Boltzmann.circle,map_add,map_smul,map_smul]
  rfl

theorem hit_carry (v ξ : Velocity) (hx : 0 < x₃.1) (θ : ℝ) :
    carry (incoming (before (hit v x₃ θ))) (incoming (after (hit v x₃ θ))) ξ =
      outgoingJet θ x₃.2 ξ := by
  rw [carry,dot,hit_incoming v hx,hit_outgoing v hx,outgoingJet,twist]
  simp only [inner_add_right,real_inner_smul_right,ray_side,real_inner_self_eq_norm_sq,ray_norm,
    one_pow,mul_one,mul_zero,add_zero]
  module

end Fisher

end FengWangKac.Boltzmann
