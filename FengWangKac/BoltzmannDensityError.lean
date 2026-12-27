import FengWangKac.BoltzmannWeightedAngular

/-! # Angular and velocity-cutoff errors for the weighted collision kernel -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}

namespace LogSlice

theorem density_abs (h : LogSlice f c C a A L) (hb : b.Folded)
    (hw : ∀ z, W z ≤ full b γ z) (p : Pair) :
    |densityExcess W f p| ≤ (collisionScale L C a * pairBell (a/2) p) * b.betaTwo * radialFactor γ (speed p) := by
  rw [densityExcess_eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2),← Real.norm_eq_abs]
  have he := norm_integral_le_of_norm_le ((b.second_integrable (incoming p)).const_mul _)
    (ae_of_all _ (h.density_angular hb hw p))
  rw [integral_const_mul,b.second_integral] at he
  linarith only [he,norm_nonneg (∫ σ, W (p,σ)*densityIncrement f p σ ∂surface)]

theorem density_difference (h : LogSlice f c C a A L)
    (he : GoodCut b ε) (hs : ε ≤ speed p) (γ : ℝ) (σ : Direction) :
    ‖full b γ (p,σ) * densityIncrement f p σ - cutoff b γ ε (p,σ) * densityIncrement f p σ‖ ≤
      (collisionScale L C a * pairBell (a/2) p) * radialFactor γ (speed p) *
        (secondWeight b (dot (incoming p) σ)-secondWeight (angleCut b ε) (dot (incoming p) σ)) := by
  rw [cutoff_rate_far b hs,angleCut_eq he.positive]
  unfold secondWeight truncatedAngle
  split
  · simp
  simp only [zero_mul,sub_zero,mul_zero]
  exact h.density_angular he.folded (fun _ => le_rfl) p σ

theorem density_angle_tail (h : LogSlice f c C a A L) (he : GoodCut b ε)
    (hs : ε ≤ speed p) (γ : ℝ) :
    |densityExcess (full b γ) f p - densityExcess (cutoff b γ ε) f p| ≤
      (collisionScale L C a * pairBell (a/2) p) * angleTail b ε * radialFactor γ (speed p) := by
  have hi := b.second_integrable (incoming p)
  have hj := (angleCut b ε).second_integrable (incoming p)
  have hd := (hi.sub' hj).const_mul ((collisionScale L C a * pairBell (a/2) p) * radialFactor γ (speed p))
  rw [densityExcess_eq,densityExcess_eq,← mul_sub,← integral_sub
    (h.density_integrable he.folded (W := full b γ) (fun _ => le_rfl) p)
    (h.density_integrable he.folded (cutoff_le b γ ε) p),
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2),← Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : (1:ℝ)/2 ≤ 1)).trans
    ((norm_integral_le_of_norm_le hd (ae_of_all _ (h.density_difference he hs γ))).trans_eq ?_)
  rw [integral_const_mul,integral_sub hi hj,b.second_integral,(angleCut b ε).second_integral,
    angleTail]
  ring

theorem density_error (h : LogSlice f c C a A L) (he : GoodCut b ε) (γ : ℝ) (v w : Velocity) :
    |densityExcess (full b γ) f (v,w) - densityExcess (cutoff b γ ε) f (v,w)| ≤
      (collisionScale L C a * pairBell (a/2) (v,w)) * angleTail b ε * radialFactor γ ‖v-w‖ +
      (2 * ((collisionScale L C a * pairBell (a/2) (v,w)) * b.betaTwo)) * (Metric.closedBall v ε).indicator
        (fun y => radialFactor γ ‖v-y‖) w := by
  have hr := radialFactor_nonneg γ (norm_nonneg (v-w))
  have hp := collisionScale_nonneg h.logControl.nonneg h.bounds.decay C
  have hh : 0 < pairBell (a/2) (v,w) := exp_pos _
  have ht := angleTail_nonneg b ε
  have hβ := b.second_pos
  by_cases hw : w ∈ Metric.closedBall v ε
  · rw [indicator_of_mem hw]
    refine (abs_sub _ _).trans ((add_le_add
      (h.density_abs he.folded (W := full b γ) (fun _ => le_rfl) (v,w))
      (h.density_abs he.folded (cutoff_le b γ ε) (v,w))).trans ?_)
    rw [two_mul,add_mul]
    exact le_add_of_nonneg_left (by positivity)
  have hs : ε ≤ speed (v,w) := by
    change ε ≤ ‖v-w‖
    rw [← dist_eq_norm,dist_comm]
    exact (lt_of_not_ge (mt Metric.mem_closedBall.mpr hw)).le
  rw [indicator_of_notMem hw,mul_zero,add_zero]
  exact h.density_angle_tail he hs γ


end LogSlice

end FengWangKac.Boltzmann
