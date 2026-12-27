import FengWangKac.BoltzmannSoftAngular
import FengWangKac.BoltzmannGoodCut

/-! # Angular cutoff error away from the removed relative velocities -/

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

theorem cutoff_rate_far (b : Angular) (hs : ε ≤ speed p) (γ : ℝ) (σ : Direction) :
    Boltzmann.cutoff b γ ε (p,σ) =
      if dot (incoming p) σ ≤ cos ε then full b γ (p,σ) else 0 := by
  rw [cutoff_eq]
  simp only [cosine,hs,or_true,and_true]
  rfl

theorem RegularSlice.angle_difference (h : RegularSlice f a m L)
    (he : GoodCut b ε) (hs : ε ≤ speed p) (γ : ℝ) (σ : Direction) :
    ‖full b γ (p,σ) * reflectedGain f p σ - cutoff b γ ε (p,σ) * reflectedGain f p σ‖ ≤
      softScale m L * radialFactor γ (speed p) *
        (secondWeight b (dot (incoming p) σ)-secondWeight (angleCut b ε) (dot (incoming p) σ)) := by
  rw [cutoff_rate_far b hs,angleCut_eq he.positive]
  unfold secondWeight truncatedAngle
  split
  · simp
  simp only [zero_mul,sub_zero,mul_zero]
  exact h.gain_bound he.folded (fun _ => le_rfl) p σ

theorem RegularSlice.excess_angle_tail (h : RegularSlice f a m L) (he : GoodCut b ε)
    (hs : ε ≤ speed p) (γ : ℝ) :
    |angularExcess (full b γ) f p - angularExcess (cutoff b γ ε) f p| ≤
      softScale m L * angleTail b ε * radialFactor γ (speed p) := by
  have hi := b.second_integrable (incoming p)
  have hj := (angleCut b ε).second_integrable (incoming p)
  have hd := (hi.sub' hj).const_mul (softScale m L * radialFactor γ (speed p))
  rw [angularExcess,angularExcess,← mul_sub,← integral_sub
    (h.gain_integrable he.folded (W := full b γ) (fun _ => le_rfl) p)
    (h.gain_integrable he.folded (cutoff_le b γ ε) p),
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2),← Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : (1:ℝ)/2 ≤ 1)).trans
    ((norm_integral_le_of_norm_le hd (ae_of_all _ (h.angle_difference he hs γ))).trans_eq ?_)
  rw [integral_const_mul,integral_sub hi hj,b.second_integral,(angleCut b ε).second_integral,
    angleTail]
  ring

theorem RegularSlice.excess_bound (h : RegularSlice f a m L) (hb : b.Folded)
    (hw : ∀ z, W z ≤ full b γ z) (ha : Axial W) (hi : W.pair.Bounded K) (p : Pair) :
    |excess W f p| ≤ softScale m L * b.betaTwo * radialFactor γ (speed p) := by
  rw [← angularExcess_eq h.density h.continuous ha (hi.integrable p)]
  exact h.excess_abs hb hw p

end FengWangKac.Boltzmann
