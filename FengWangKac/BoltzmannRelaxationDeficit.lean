import FengWangKac.BoltzmannRelaxationConvergence
import Mathlib.Algebra.QuadraticDiscriminant

/-! # Control of the energy-weighted distance by the deficit relative to equilibrium -/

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

theorem deficit_point {w₀ : ℝ} (hx : 0 ≤ x₀) (hy : 0 ≤ y₀) (hw : 0 ≤ w₀) (δ : ℝ) :
    δ * |w₀*x₀-w₀*y₀| ≤ δ * (w₀*x₀-w₀*y₀) + δ^2 * (w₀^2 * y₀) +
      (|x₀-y₀|-(x₀-y₀))/2 := by
  rw [← mul_sub,abs_mul,abs_of_nonneg hw]
  rcases le_total x₀ y₀ with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [mul_nonneg (sq_nonneg (δ*w₀-1)) (sub_nonneg.mpr h),
      mul_nonneg (sq_nonneg (δ*w₀)) hx]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [mul_nonneg (sq_nonneg (δ*w₀)) hy]

theorem equal_energy (hf : LogSlice f c C a A L) (hg : Stationary g d M l D)
    (hs : SameMoments f g) :
    (∫ v, linearEnergy v * f v) = ∫ v, linearEnergy v * g v := by
  simp only [linearEnergy,add_mul,one_mul]
  rw [integral_add hf.density.integrable (energy_int hf.density hf.bounds),
    integral_add hg.density.integrable (energy_int hg.density hg.bounds),hs.mass,hs.energy]

theorem deficit (hf : LogSlice f c C a A L) (hg : Stationary g d M l D)
    (hs : SameMoments f g) (δ : ℝ) :
    δ * weightedDistance f g ≤ δ^2 * moment 4 g + velocityL1 f g / 2 := by
  have hi := (energy_density hf).sub' (stationary_energy hg)
  have hj := hf.density.integrable.sub' hg.density.integrable
  have hk := moment_int hg.density hg.bounds (show 0 < 4 by decide)
  have hm := integral_mono (hi.abs.const_mul δ) (((hi.const_mul δ).add''
    (hk.const_mul (δ^2))).add'' ((hj.abs.sub' hj).div_const 2)) (fun v => by
      have he := deficit_point (hf.density.pos v).le (hg.density.pos v).le
        (linearEnergy_pos v).le δ
      have hw : linearEnergy v ^ 2 = bracket v ^ 4 := by
        rw [show 4 = 2*2 by decide, pow_mul,bracket_sq]; rfl
      rw [hw] at he
      exact he)
  rw [integral_add ((hi.const_mul δ).add'' (hk.const_mul (δ^2)))
      ((hj.abs.sub' hj).div_const 2),
    integral_add (hi.const_mul δ) (hk.const_mul (δ^2)),integral_div,
    integral_sub hj.abs hj,integral_sub hf.density.integrable hg.density.integrable,
    hs.mass,sub_self,sub_zero,integral_const_mul,integral_const_mul,
    integral_sub (energy_density hf) (stationary_energy hg),equal_energy hf hg hs,
    sub_self,mul_zero,zero_add,integral_const_mul] at hm
  exact hm

theorem weighted_estimate (hf : LogSlice f c C a A L) (hg : Stationary g d M l D)
    (hs : SameMoments f g) :
    weightedDistance f g ≤ √(2 * moment 4 g * velocityL1 f g) := by
  have hd : discrim (moment 4 g) (-weightedDistance f g) (velocityL1 f g / 2) ≤ 0 :=
    discrim_le_zero (fun x => by linarith only [deficit hf hg hs x])
  unfold discrim at hd
  apply Real.le_sqrt_of_sq_le
  linarith only [hd]

end Relaxation

end FengWangKac.Boltzmann
