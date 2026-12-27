import FengWangKac.BoltzmannPacketLogWindow

/-! # Testing an initial density expansion without assumptions on the subsequent weak evolution -/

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
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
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
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Packets
open Matching
variable {j₀ k₀ : ℕ} {ε₀ δ₀ : ℝ}
open InformationTheory
variable {π₁ : ℕ → ℝ → Measure Velocity} {X : ∀ n, 2 ≤ n → ℝ → State n}
variable {U₁ U₂ : Set ℝ} {S₁ S₂ : Set Direction}
variable {μ₁ μ₂ μ₃ μ₄ : Measure Velocity} {G₁ G₂ : Pair → ℝ} {A₀ : ℝ}
variable {curve : ℝ → Measure Velocity}

open Tilt

theorem Cover.first_moment (hc : Cover ψ H₁ H₂ B) (hf : LogSlice f c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) (hg : PositiveDensity g)
    (he : Expected volume (firstError b γ f g t) D) :
    |(∫ v, ψ v ∂velocityLaw g) - (∫ v, ψ v ∂velocityLaw f) -
      t*meanPair (variation b γ ψ) (velocityLaw f) (velocityLaw f)| ≤ D := by
  have hp := hc.smooth.continuous
  have hi : Integrable ψ := hp.integrable_of_hasCompactSupport hc.compact
  have hu : ∀ v, ‖ψ v‖ ≤ 1 := fun v =>
    (Real.norm_of_nonneg (hc.bounds v).1).trans_le (hc.bounds v).2
  have hj (g : Velocity → ℝ) (hg : PositiveDensity g) : Integrable (fun v => ψ v * g v) :=
    hg.integrable.bdd_mul hp.aestronglyMeasurable ⟨1,hu⟩
  have hs : Measurable (softQ b γ f) :=
    (measurable_angularProjection hf.continuous.measurable _).mul hf.continuous.measurable
  have hq : Integrable (fun v => ψ v * softQ b γ f v) := by
    refine (hi.norm.mul_const (densityBound L C a b.betaTwo)).mono'
      (hp.measurable.mul hs).aestronglyMeasurable ?_
    filter_upwards with v
    rw [norm_mul,Real.norm_eq_abs (softQ _ _ _ _)]
    exact mul_le_mul_of_nonneg_left (hf.collision_bound hb hγ _) (norm_nonneg _)
  have hf' := (hj g hg).sub' (hj f hf.density)
  rw [velocityLaw_integral hg,velocityLaw_integral hf.density,
    ← soft_weak_test hf hb hγ hc.two hc.curvature hu hi,← integral_const_mul,
    ← integral_sub (hj g hg) (hj f hf.density),← integral_sub hf' (hq.const_mul t),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (hf'.sub' (hq.const_mul t)).norm he.integrable ?_).trans he.le)
  intro v
  change ‖ψ v*g v - ψ v*f v - t*(ψ v*softQ b γ f v)‖ ≤ _
  rw [show ψ v*g v - ψ v*f v - t*(ψ v*softQ b γ f v) =
    ψ v * (g v - (f v+t*softQ b γ f v)) by ring,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hu v)).trans_eq (Real.norm_eq_abs _)

end Packets

end FengWangKac.Boltzmann
