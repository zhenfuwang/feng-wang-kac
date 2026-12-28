import FengWangKac.BoltzmannRelaxationWeighted

/-! # Passing quadratic tests to the pointwise limit -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Relaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix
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
variable {x₀ y₀ x₁ y₁ x₂ y₂ X₀ Y₀ G₁ K₂ a₀ b₀ d₀' δ₀ : ℝ} {i₁ j₁ : ℕ}
variable {seq : ℕ → Velocity → ℝ} {times : ℕ → ℝ}
variable {U₀ : Orthogonal} {κ : Velocity → ℝ} {φ₀ : ℕ → ℕ} {p₀ : Pair} {a₁ a₂ s₁ s₂ : ℝ}

theorem test_int (ht : QuadraticTest ψ K) (hi : Integrable (weight 3 f))
    (hm : AEStronglyMeasurable f volume) : Integrable (fun v => ψ v * f v) := by
  refine (hi.norm.const_mul K).mono' (ht.measurable.aestronglyMeasurable.mul hm) ?_
  filter_upwards with v
  rw [norm_mul,weight,norm_mul,Real.norm_of_nonneg (pow_nonneg (bracket_pos _).le _),← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((ht.bound v).trans
    (mul_le_mul_of_nonneg_left ?_ ht.nonneg)) (norm_nonneg _)
  change 1+‖v‖^2 ≤ bracket v^3
  rw [← bracket_sq]
  exact pow_le_pow_right₀ (bracket_ge_one v) (by decide)

theorem Tight.test (h : Tight seq f C K) (ht : QuadraticTest ψ L) :
    Tendsto (fun n => ∫ v, ψ v * seq n v) atTop (𝓝 (∫ v, ψ v * f v)) := by
  have hl := h.weighted.const_mul L
  rw [mul_zero] at hl
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hl
  rw [← integral_sub (test_int ht (h.third n).integrable (h.continuous n).aestronglyMeasurable)
    (test_int ht h.expected.integrable h.measurable),← integral_const_mul]
  refine norm_integral_le_of_norm_le ((h.integrable n).const_mul _) ?_
  filter_upwards with v
  rw [← mul_sub,norm_mul,Real.norm_eq_abs (seq n v - f v),distance,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ht.bound v) (abs_nonneg _)

theorem Limit.mean (hl : Limit seq a f) (hs : Samples b γ seq g B M) (hg : Third g)
    (ha : 0 < a) (c : ℝ) (z : Velocity) (d : ℝ) :
    (∫ v, polynomial c z d v * f v) = ∫ v, polynomial c z d v * blur a g v := by
  refine tendsto_nhds_unique ((hl.tight hs ha).test (polynomial_test c z d)) ?_
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
    (blur_same (hs.finite n) hg (hs.conserved n) ha c z d).symm)

end Relaxation

end FengWangKac.Boltzmann
