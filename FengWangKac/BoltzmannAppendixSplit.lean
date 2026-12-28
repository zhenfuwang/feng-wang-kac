import FengWangKac.BoltzmannAppendixLoss

/-! # Positive and negative parts in the weak bilinear identity -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}

open Decay

theorem split_input (hg : Second 8 g M) :
    ∃ g₁ g₂ : Velocity → ℝ, Input g₁ M ∧ Input g₂ M ∧
      (∀ v, g v = g₁ v - g₂ v) ∧ (∀ v, |g v| = g₁ v + g₂ v) := by
  have hi := hg.integrable (by decide)
  have hh (v : Velocity) : |g v| ≤ M :=
    (hg.value v).trans (mul_le_of_le_one_right hg.nonneg (tail_one _ _))
  refine ⟨fun v => (|g v|+g v)/2,fun v => (|g v|-g v)/2,?_,?_,fun v => ?_,fun v => ?_⟩
  · exact ⟨(hg.continuous.abs.add hg.continuous).div_const _,
      fun v => by linarith [neg_le_abs (g v)],fun v => by linarith [hh v,le_abs_self (g v)],
      (hi.abs.add'' hi).div_const 2⟩
  · exact ⟨(hg.continuous.abs.sub hg.continuous).div_const _,
      fun v => by linarith [le_abs_self (g v)],fun v => by linarith [hh v,neg_le_abs (g v)],
      (hi.abs.sub' hi).div_const 2⟩
  · ring
  ring

theorem test_split (hw : W.pair.Bounded K) (hf : Integrable f)
    (hg : Integrable g) (hi : Integrable h) (hj : Integrable h₀)
    (he : ∀ v, g v = h v - h₀ v) (hm : Measurable ψ) (hp : ∀ v, ‖ψ v‖ ≤ 1) :
    (∫ v, ψ v * Q W f g v) = (∫ v, ψ v * Q W f h v) - ∫ v, ψ v * Q W f h₀ v := by
  have hu := first_change hw hf hi hm hp
  have hv := first_change hw hf hj hm hp
  rw [(first_change hw hf hg hm hp).2,hu.2,hv.2,← integral_sub hu.1 hv.1]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [firstChange,product,he]
  ring

theorem test_le (hw : W.pair.Bounded K) (hf : Integrable f)
    (hg : Integrable g) (hp : ∀ v, ‖ψ v‖ ≤ 1) :
    |∫ v, ψ v * Q W f g v| ≤ ∫ v, |Q W f g v| := by
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (Q_integrable hw hf hg).abs (ae_of_all _ fun v => by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hp v)).trans_eq (Real.norm_eq_abs _))

end Appendix

end FengWangKac.Boltzmann
