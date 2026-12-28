import FengWangKac.BoltzmannSpreadCollision

/-! # Continuity of the noncutoff collision operator in time at every velocity -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Spread
open LongTime Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {z y : Velocity} {U : Frame} {X₀ : Spin} {κ η d₀ ρ : ℝ} {j₀ k₀ : ℕ}

theorem increment_continuous (h : LogSolution b γ u T c C a A L) (p : Pair)
    (σ : Direction) : ContinuousOn (fun t => densityIncrement (u t) p σ) (Icc 0 T) := by
  have hp (p : Pair) : ContinuousOn (fun t => product (u t) (u t) p) (Icc 0 T) :=
    (h.continuous_time _).mul (h.continuous_time _)
  have he : ContinuousOn (fun t => mirrorSum (product (u t) (u t)) p σ) (Icc 0 T) :=
    ((hp _).sub (hp _)).add ((hp _).sub (hp _))
  refine he.congr ?_
  intro r hr
  dsimp only
  rw [densityIncrement,mul_comm,reflectedGain_eq (h.slice r hr).density]

theorem angular_continuous (h : LogSolution b γ u T c C a A L)
    (hb : b.Folded) (p : Pair) :
    ContinuousOn (fun t => densityExcess (full b γ) (u t) p) (Icc 0 T) := by
  simp_rw [densityExcess_eq]
  apply continuousOn_const.mul
  refine continuousOn_of_dominated
    (F := fun t σ => full b γ (p,σ) * densityIncrement (u t) p σ)
    ?_ ?_ ((b.second_integrable (Boltzmann.incoming p)).const_mul
      (collisionScale L C a * pairBell (a/2) p * radialFactor γ (speed p))) ?_
  · intro t ht
    exact ((h.slice t ht).density_integrable hb (W := full b γ) (fun _ => le_rfl)
      p).aestronglyMeasurable
  · intro t ht
    exact ae_of_all _ ((h.slice t ht).density_angular hb (W := full b γ) (fun _ => le_rfl) p)
  exact ae_of_all _ fun σ => continuousOn_const.mul (increment_continuous h p σ)

theorem collision_continuous (h : LogSolution b γ u T c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) (v : Velocity) :
    ContinuousOn (fun t => softQ b γ (u t) v) (Icc 0 T) := by
  simp_rw [softQ,← densityProjection_eq]
  have hu := weightedRadial_mean (half_pos h.initial.bounds.decay) hγ v
  refine continuousOn_of_dominated (F := fun t w => densityExcess (full b γ) (u t) (v,w))
    ?_ ?_ (hu.integrable.const_mul (collisionScale L C a*b.betaTwo)) ?_
  · intro t ht
    exact ((h.slice t ht).density_finite hb (W := full b γ) (fun _ => le_rfl)
      hγ v).aestronglyMeasurable
  · intro t ht
    filter_upwards with w
    rw [Real.norm_eq_abs]
    refine ((h.slice t ht).density_abs hb (W := full b γ) (fun _ => le_rfl) (v,w)).trans_eq ?_
    unfold weightedRadial speed relative
    dsimp
    ring
  exact ae_of_all _ fun w => angular_continuous h hb (v,w)

end Spread

end FengWangKac.Boltzmann
