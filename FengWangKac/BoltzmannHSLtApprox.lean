import FengWangKac.BoltzmannHSLtDual
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! # A single continuous approximation under two pair laws -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.PairLimit
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}


open Appendix.Regularized Viscosity
variable {P : Scheme b γ f} {Z : ∀ n, ℝ → State n}
variable {J₁ J₂ : Pair → ℝ} {X₁ X₂ : Configuration n → ℝ} {i₁ i₂ : Fin n}

variable {W₀ : Rate} {F F' : Event → ℝ} {X₀ : Spin}
variable {V₀ : Event} {M₀ : ℝ≥0∞}


namespace Comparison

theorem clipped_error {x y M : ℝ} (hx : |x| ≤ M) :
    |x - max (-M) (min M y)| ≤ ‖x-y‖ := by
  rw [Real.norm_eq_abs]
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  apply abs_le.mpr
  constructor
  · rw [neg_le,neg_sub]
    have h := neg_le_abs (x-y)
    rw [neg_sub] at h
    rcases le_total (-M) (min M y) with hl|hl
    · rw [max_eq_right hl]
      exact (sub_le_sub_right (min_le_right _ _) _).trans h
    rw [max_eq_left hl]
    exact le_trans (sub_nonpos.mpr h₁) (abs_nonneg _)
  have h := le_abs_self (x-y)
  rcases le_total M y with hl|hl
  · rw [min_eq_left hl]
    exact le_trans (sub_nonpos.mpr (h₂.trans (le_max_right _ _))) (abs_nonneg _)
  rw [min_eq_right hl]
  exact (sub_le_sub_left (le_max_right _ _) _).trans h

theorem approximate (hf : PositiveDensity f) (hg : Density g) (hJ : Test J₁ M)
    (hε : 0 < ε) :
    ∃ J₂ : Pair → ℝ, Test J₂ M ∧ Continuous J₂ ∧
      (∫ p, product f f p * |J₁ p - J₂ p|) ≤ ε ∧
      (∫ p, product g g p * |J₁ p - J₂ p|) ≤ ε := by
  have hp (p : Pair) : 0 ≤ product f f p := mul_nonneg (hf.pos _).le (hf.pos _).le
  have hq (p : Pair) : 0 ≤ product g g p := mul_nonneg (hg.nonneg _) (hg.nonneg _)
  have hp' : Integrable (product f f) := hf.integrable.mul_prod hf.integrable
  have hq' : Integrable (product g g) := hg.integrable.mul_prod hg.integrable
  let w := fun p => product f f p + product g g p
  have hw (p) : 0 ≤ w p := add_nonneg (hp p) (hq p)
  have hi : Integrable w := hp'.add hq'
  let ρ := Sharp.weighted volume w
  letI : IsFiniteMeasure ρ := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  have hj : Integrable J₁ ρ :=
    (integrable_weighted hi (ae_of_all _ hw) _).mpr (hJ.int hi)
  obtain ⟨q,hb,hc⟩ := hj.exists_boundedContinuous_integral_sub_le hε
  let H := fun p => max (-M) (min M (q p))
  have hH : Continuous H := continuous_const.max (continuous_const.min q.continuous)
  have ht : Test H M := ⟨hH.measurable,hJ.nonneg,fun p => abs_le.mpr
    ⟨le_max_left _ _,max_le (neg_le_self hJ.nonneg) (min_le_left _ _)⟩⟩
  have hu : (∫ p, |J₁ p - H p| ∂ρ) ≤ ε :=
    (integral_mono ((integrable_weighted hi (ae_of_all _ hw) _).mpr
      ((deviation hJ ht).int hi)) (hj.sub hc).norm
      (fun p => clipped_error (hJ.bound p))).trans hb
  rw [integral_weighted hi (ae_of_all _ hw)] at hu
  refine ⟨H,ht,hH,?_,?_⟩
  · exact (integral_mono ((deviation hJ ht).int hp') ((deviation hJ ht).int hi)
      fun p => mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hq p)) (abs_nonneg _)).trans hu
  exact (integral_mono ((deviation hJ ht).int hq') ((deviation hJ ht).int hi)
    fun p => mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hp p)) (abs_nonneg _)).trans hu

end Comparison

end Continuation.PairLimit
end FengWangKac.Boltzmann
