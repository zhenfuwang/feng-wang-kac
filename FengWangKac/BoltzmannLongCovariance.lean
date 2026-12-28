import FengWangKac.BoltzmannLongAffinePair

/-! # The normalized density solves the equation with rescaled angular intensity -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}

theorem affine_excess (w : Velocity) (hr : 0 < r) (b : Angular) (γ : ℝ)
    (f : Velocity → ℝ) (p : Pair) :
    angularExcess (full (scaledAngular b (Real.rpow_pos_of_pos hr γ)) γ)
      (rescale w r f) p = angularExcess (full b γ) f (affinePair w r p) := by
  rw [angularExcess,angularExcess]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [reflectedGain,affine_rate w hr,affine_ratio w hr,affine_incoming w hr]

theorem affine_projection (w : Velocity) (hr : 0 < r) (b : Angular) (γ : ℝ)
    (f : Velocity → ℝ) (v : Velocity) :
    angularProjection (full (scaledAngular b (Real.rpow_pos_of_pos hr γ)) γ)
      (rescale w r f) v = angularProjection (full b γ) f (affineVelocity w r v) := by
  rw [angularProjection,angularProjection,← rescale_integral hr w
    (fun z => angularExcess (full b γ) f (affineVelocity w r v,z)*f z)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [affine_excess w hr]
  simp only [affinePair,rescale]
  ring

theorem affine_collision (w : Velocity) (hr : 0 < r) (b : Angular) (γ : ℝ)
    (f : Velocity → ℝ) (v : Velocity) :
    softQ (scaledAngular b (Real.rpow_pos_of_pos hr γ)) γ (rescale w r f) v =
      r^3 * softQ b γ f (affineVelocity w r v) := by
  rw [softQ,softQ,affine_projection w hr,rescale]
  ring

theorem affine_solution (hu : LogSolution b γ u T c C a A L) (hr : 0 < r) (w : Velocity) :
    LogSolution (scaledAngular b (Real.rpow_pos_of_pos hr γ)) γ (rescaledFlow w r u)
      T (r^3*(c*exp (-2*A*‖w‖^2))) (r^3*(C*exp (a*‖w‖^2)))
      (a/2*r^2) (2*A*r^2) (affineLogBound w r L) := by
  refine ⟨hu.time,fun t ht => affine_slice (hu.slice t ht) hr w,fun v => ?_,fun v t ht => ?_⟩
  · simp only [rescaledFlow,affine_collision w hr]
    exact (hu.integrable _).const_mul _
  simp only [rescaledFlow,affine_collision w hr]
  rw [intervalIntegral.integral_const_mul,rescale,rescale,hu.equation _ _ ht,mul_add]

theorem affine_regular (hu : Regular b γ u) (hr : 0 < r) (w : Velocity) :
    Regular (scaledAngular b (Real.rpow_pos_of_pos hr γ)) γ (rescaledFlow w r u) := by
  intro T ht
  obtain ⟨_,_,_,_,_,hf⟩ := hu T ht
  exact ⟨_,_,_,_,_,affine_solution hf hr w⟩

end LongTime

end FengWangKac.Boltzmann
