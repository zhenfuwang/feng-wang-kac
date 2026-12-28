import FengWangKac.BoltzmannRelaxationTest

/-! # Uniform bounds for capped sixth moment tests on a collision sphere -/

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

theorem cap_sixth (j : ℕ) : Measurable (capTest sixth j) :=
  Measurable.ite (measurableSet_le sixth_continuous.measurable.norm measurable_const)
    sixth_continuous.measurable measurable_const

theorem cap_le (j : ℕ) (v : Velocity) : ‖capTest sixth j v‖ ≤ sixth v := by
  unfold capTest
  split_ifs
  · exact (Real.norm_of_nonneg (sixth_nonneg _)).le
  rw [norm_zero]
  exact sixth_nonneg _

theorem sixth_cube (v : Velocity) : sixth v = linearEnergy v ^ 3 := by
  change bracket v^6 = (1+‖v‖^2)^3
  rw [← bracket_sq,← pow_mul]

theorem cap_change (j : ℕ) (x : Event) :
    ‖collisionChange (capTest sixth j) x‖ ≤ 4 * pairSize (before x) ^ 3 := by
  have he : pairSize (after x) = pairSize (before x) := by
    rw [pairSize,pairSize,after,before,energy_outgoing]
  have h (p : Pair) (v : Velocity) (hv : linearEnergy v ≤ pairSize p) :
      ‖capTest sixth j v‖ ≤ pairSize p^3 :=
    (cap_le _ _).trans ((sixth_cube _).trans_le (pow_le_pow_left₀ (linearEnergy_pos _).le hv 3))
  have hl (p : Pair) := h p _ (pairSize_left p)
  have hr (p : Pair) := h p _ (pairSize_right p)
  have ha := hl (after x)
  have hb := hr (after x)
  rw [he] at ha hb
  refine (norm_sub_le _ _).trans ?_
  exact le_trans (add_le_add (norm_sub_le _ _) le_rfl)
    (le_trans (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl)
      (by linarith only [ha,hb,hl (before x),hr (before x)]))

theorem cap_weight (hf : PositiveDensity f) (j : ℕ) (x : Event) :
    ‖product f f (before x) * collisionChange (capTest sixth j) x‖ ≤
      4 * product (weight 6 f) (weight 6 f) (before x) := by
  rw [norm_mul,Real.norm_of_nonneg (product_pos hf _).le]
  have hp : 0 ≤ pairSize (before x) :=
    (linearEnergy_pos _).le.trans (pairSize_left _)
  have hm := pow_le_pow_left₀ hp (pairSize_mul (before x).1 (before x).2) 3
  rw [mul_pow,← sixth_cube,← sixth_cube] at hm
  refine (mul_le_mul_of_nonneg_left ((cap_change j x).trans
    (mul_le_mul_of_nonneg_left hm (by norm_num))) (product_pos hf _).le).trans_eq ?_
  unfold product weight sixth
  ring

end Relaxation

end FengWangKac.Boltzmann
