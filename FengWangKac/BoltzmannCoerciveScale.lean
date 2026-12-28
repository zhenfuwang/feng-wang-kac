import FengWangKac.BoltzmannCoerciveLogs

/-! # Absorbing the loss in an exponential comparison into the outgoing decay -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Q Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}

def fraction (c C a A : ℝ) := min (1/4) (a / (32 * logCost c C A))

theorem fraction_pos (hf : TwoGaussians f c C a A) : 0 < fraction c C a A :=
  lt_min (by norm_num) (div_pos hf.decay (mul_pos (by norm_num) hf.logCost_pos))

theorem fraction_le (c C a A : ℝ) : 4 * fraction c C a A ≤ 1 := by
  unfold fraction
  linarith only [min_le_left ((1:ℝ)/4) (a/(32*logCost c C A))]

theorem fraction_cost (hf : TwoGaussians f c C a A) :
    fraction c C a A * (2 * logCost c C A) ≤ a/16 := by
  have h : fraction c C a A ≤ a/(32 * logCost c C A) := min_le_right _ _
  rw [le_div_iff₀ (mul_pos (by norm_num) hf.logCost_pos)] at h
  linarith only [h]

theorem linear_absorption (hδ : 0 < δ) (hu : 0 < x) (hy : 0 < y)
    (h : exp (δ*B)*max x y ≤ ρ) (hδ' : δ ≤ 1) :
    Small B δ (δ⁻¹*ρ) x y := by
  have hm : 0 ≤ max x y := le_max_of_le_left hu.le
  have hr := (mul_nonneg (exp_pos _).le hm).trans h
  refine ⟨hu,hy,h.trans (le_mul_of_one_le_left hr ((one_le_inv₀ hδ).mpr hδ')),?_⟩
  rw [← mul_le_mul_iff_right₀ hδ,mul_inv_cancel_left₀ hδ.ne',← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (δ*B)] :
    δ*B ≤ exp (δ*B)) hm).trans h

end HardRelaxation

end FengWangKac.Boltzmann
