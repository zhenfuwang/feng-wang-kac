import FengWangKac.BoltzmannRatioBall

/-! # Controlling the gain information by one common quantity for all particle cutoffs -/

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
variable {rate source : ℝ → ℝ}

open Metric

theorem pair_columns {q : Pair → ℝ} (hm : Measurable q) (hp : ∀ p, 0 ≤ q p)
    (hc : ∀ w, Expected volume (fun v => q (v,w)) (h w)) (he : Expected volume h C) :
    Expected volume q C := by
  have hi : Integrable q (volume.prod volume) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun w => (hc w).integrable,?_⟩
    refine he.integrable.mono'
      hm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
    filter_upwards with w
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Real.norm_of_nonneg (hp _)]
    exact (hc w).le
  refine ⟨hi,?_⟩
  change (∫ p, q p ∂volume.prod volume) ≤ C
  rw [integral_prod_symm _ hi]
  exact (integral_mono hi.integral_prod_right he.integrable (fun w => (hc w).le)).trans he.le

def informationBound (b : Angular) (γ L R : ℝ) (f : Velocity → ℝ) :=
  localGainFactor γ L * R^3 * ∫ v in closedBall (0 : Velocity) R,
    marginalRatio (largeRate b γ) f v

theorem informationBound_nonneg (b : Angular) (γ L : ℝ) (hR : 0 ≤ R) (hf : PositiveDensity f) :
    0 ≤ informationBound b γ L R f :=
  mul_nonneg (mul_nonneg (localGainFactor_pos _ _).le (pow_nonneg hR _))
    (integral_nonneg (marginalRatio_nonneg _ hf))

theorem LogSlice.quotient_bound (h : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ θ l D) (hR : 1 ≤ R) (ε : ℝ) :
    Expected volume (gainQuotient (largeCut b γ ε) f R) (informationBound b γ L R f) := by
  let G := marginalRatio (largeRate b γ) f
  let U := closedBall (0 : Velocity) R
  have hg : Expected volume (U.indicator G) (∫ v in U, G v) :=
    ⟨(integrable_indicator_iff measurableSet_closedBall).mpr
      (h.ratio_ball (largeRate_bounded hb hγ) R),(integral_indicator measurableSet_closedBall).le⟩
  refine pair_columns (measurable_gainQuotient _ h.continuous.measurable R)
    (gainQuotient_nonneg _ h.density _) (h.quotient_column hγ hb hR ε) ?_
  exact hg.scale (mul_nonneg (localGainFactor_pos _ _).le
    (pow_nonneg (zero_le_one.trans hR) _))

theorem LogSlice.information_le (h : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ θ l D) (hR : 1 ≤ R) (ε : ℝ) :
    gainInformation (largeCut b γ ε) f R ≤ informationBound b γ L R f :=
  (h.quotient_bound hγ hb hR ε).le

end FengWangKac.Boltzmann
