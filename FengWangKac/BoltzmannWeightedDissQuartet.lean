import FengWangKac.BoltzmannWeightedDissSide
import FengWangKac.BoltzmannPowerWeightGap

/-! # Weighted coercivity after exchange and reversal of a collision -/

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
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
namespace PowerWeight
open Approximation
variable {seq seq' : ℕ → Velocity → ℝ}
variable {m : ℕ}
variable (j₀ : ℕ)
namespace Retained
open Weighted

def cost (f : Velocity → ℝ) (x : Event) :=
  product f f (before x) * gain j₀ f (before x) (after x)

def diss (b : Angular) (γ : ℝ) (f : Velocity → ℝ) :=
  ∫ x, cost j₀ f x ∂(full b γ).law

theorem cost_nonneg (hf : PositiveDensity f) (x : Event) :
    0 ≤ cost j₀ f x := mul_nonneg (product_pos hf _).le (gain_nonneg _ _ _ _)

theorem diss_nonneg (b : Angular) (γ : ℝ) (hf : PositiveDensity f) : 0 ≤ diss j₀ b γ f :=
  integral_nonneg (cost_nonneg j₀ hf)

theorem measurable_cost (hf : LogSlice f c C a A L) : Measurable (cost j₀ f) := by
  have ha : Measurable after := continuous_outgoing.measurable
  have hd := hf.continuous.measurable
  have hs : Measurable (logGradient f) :=
    (InnerProductSpace.toDual ℝ Velocity).symm.continuous.measurable.comp (measurable_fderiv _ _)
  have hr : Measurable (parallel f) := (hs.comp measurable_fst).add (hs.comp measurable_snd)
  have hm : Measurable (product f f) := (hd.comp measurable_fst).mul (hd.comp measurable_snd)
  have hi := shell_floor_measurable j₀
  have hw := (weight_continuous j₀).measurable
  have hu : Measurable (surplus j₀) := (hw.comp measurable_fst).sub hi
  have hg : Measurable (fun z : Pair => logGradient f z.1) := hs.comp measurable_fst
  exact (hm.comp measurable_fst).mul ((((hi.comp ha).div_const _).mul
    (((hr.comp measurable_fst).sub (hr.comp ha)).norm.pow_const (2:ℕ))).add
    (((hu.comp ha).div_const _).mul
      (((hg.comp measurable_fst).sub (hg.comp ha)).norm.pow_const (2:ℕ))))

theorem quartet (hf : PositiveDensity f) (hγ : VerySoft γ) (x : Event) :
    total j₀ γ f x + total j₀ γ f (reversal x) + cost j₀ f x ≤ 2 * (floorWeight j₀ (before x) * balance γ f x) +
      108 * mismatchCost f (penalty j₀) x + 54 * (baseError j₀ f x + baseError j₀ f (reversal x)) := by
  have hi := payment_eq j₀ f (reversal x)
  rw [before_reverse,after_reverse] at hi
  have hi' : 54*mismatchCost f (penalty j₀) x =
      (product f f (before x)+product f f (after x)) *
      (54*penalty j₀ (before x)*defectRatio f (before x) (after x)^2) := by
    rw [mismatchCost,← ratio_sq hf (before x) (after x)]
    ring
  rw [show 108*mismatchCost f (penalty j₀) x =
      54*mismatchCost f (penalty j₀) x + 54*mismatchCost f (penalty j₀) x by ring,
    ← add_assoc _ (54*mismatchCost _ _ _),← principal_eq j₀ hf,hi',cost,
    (total_def j₀),(total_def j₀),before_reverse,after_reverse,
    ← payment_eq j₀ f x,← hi]
  have hr : speed (after x) = speed (before x) := speed_outgoing _ _
  by_cases h : speed (before x) = 0
  · have he : after x = before x := unchanged (sub_eq_zero.mp (norm_eq_zero.mp h)) _
    simp [he,work_self,principal,defectRatio,payment,margin,h,gain,increment]
  have hc : center (after x) = center (before x) := center_outgoing _ _
  have he : energy (after x) = energy (before x) := energy_outgoing _ _
  have h' := hr.trans_ne h
  rw [exchange_weighted j₀ γ f h h',exchange_weighted j₀ γ f h' h,weighted_reversal j₀ hf hr]
  have h₁ := side j₀ hγ f hc hr he (lt_of_le_of_ne (speed_nonneg _) (Ne.symm h))
  have h₂ := side j₀ hγ f hc.symm hr.symm he.symm (lt_of_le_of_ne (speed_nonneg _) h'.symm)
  rw [principal_flip j₀ γ f hr he, ratio_flip f (before x) (after x), neg_sq,
    show penalty j₀ (after x) = penalty j₀ (before x) by
      simp only [penalty,allowance,pairSize,hr,he]] at h₂
  linarith only [mul_le_mul_of_nonneg_left h₁ (product_pos hf (before x)).le,
    mul_le_mul_of_nonneg_left h₂ (product_pos hf (after x)).le,
    mul_nonneg (product_pos hf (after x)).le (gain_nonneg j₀ f (after x) (before x))]

end Retained
end PowerWeight
end Fisher
end FengWangKac.Boltzmann
