import FengWangKac.BoltzmannRelaxationSamples
import FengWangKac.BoltzmannLogSquare
import FengWangKac.BoltzmannPolar

/-! # Approximating a uniform angular average under almost everywhere positivity -/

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

def omitted (b : Angular) (n : ℕ) (c : ℝ) := 1 - min 1 ((n:ℝ) * b c)

def missing (b : Angular) (n : ℕ) := ∫ σ, omitted b n (dot pole σ) ∂surface

theorem omitted_range (b : Angular) (n : ℕ) (c : ℝ) : omitted b n c ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr (min_le_left _ _),sub_le_self _ (le_min zero_le_one
    (mul_nonneg (Nat.cast_nonneg _) (b.nonneg _)))⟩

theorem omitted_measurable (b : Angular) (n : ℕ) : Measurable (omitted b n) :=
  measurable_const.sub (measurable_const.min (measurable_const.mul b.measurable))

theorem omitted_int (b : Angular) (n : ℕ) (e : Direction) :
    Integrable (fun σ => omitted b n (dot e σ)) surface := by
  refine (integrable_const (1:ℝ)).mono' ((omitted_measurable b n).comp
    (show Measurable (dot e) by unfold dot; fun_prop)).aestronglyMeasurable ?_
  filter_upwards with σ
  rw [Real.norm_of_nonneg (omitted_range _ _ _).1]
  exact (omitted_range _ _ _).2

theorem missing_limit (hb : MildKernel b γ) : Tendsto (missing b) atTop (𝓝 0) := by
  have ht : (∀ᵐ σ ∂surface,
      Tendsto (fun n => omitted b n (dot pole σ)) atTop (𝓝 0)) := by
    filter_upwards [hb.positive pole] with σ hσ
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (1 / b (dot pole σ)))] with n hn
    rw [omitted,min_eq_left ((div_le_iff₀ hσ).mp hn),sub_self]
  rw [← integral_zero Direction ℝ (μ := surface)]
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (omitted_int b n pole).aestronglyMeasurable) (integrable_const 1) ?_ ht
  intro n
  filter_upwards with σ
  rw [Real.norm_of_nonneg (omitted_range _ _ _).1]
  exact (omitted_range _ _ _).2

end Relaxation

end FengWangKac.Boltzmann
