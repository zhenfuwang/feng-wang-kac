import FengWangKac.BoltzmannHardContrast

/-! # Uniform estimates for small and large logarithmic differences -/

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

theorem decay_lower (hx : 0 ≤ x) : min x 1 ≤ 2 * (1-exp (-x)) := by
  have h := Real.add_one_le_exp x
  rw [exp_neg]
  have hi : (exp x)⁻¹ * (x+1) ≤ 1 := (inv_mul_le_iff₀ (exp_pos _)).mpr (by simpa using h)
  have h₁ : (exp x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_exp_iff.mpr hx)
  rcases le_total x 1 with hs|hs
  · rw [min_eq_left hs]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h₁)]
  rw [min_eq_right hs]
  nlinarith [mul_le_mul_of_nonneg_left hs (inv_pos.mpr (exp_pos x)).le]

theorem decay_upper (x : ℝ) : 1 - exp (-x) ≤ min x 1 :=
  le_min (by linarith only [Real.add_one_le_exp (-x)]) (sub_le_self _ (exp_pos _).le)

def modulus (x : ℝ) := min x 1 * x

theorem modulus_nonneg (hx : 0 ≤ x) : 0 ≤ modulus x :=
  mul_nonneg (le_min hx zero_le_one) hx

theorem modulus_scale (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hx : 0 ≤ x) (hy : δ*x ≤ y) :
    δ^2 * modulus x ≤ modulus y := by
  have hh : δ * min x 1 ≤ min y 1 := by
    refine le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) hδ).trans hy) ?_
    exact (mul_le_mul_of_nonneg_left (min_le_right x 1) hδ).trans (by simpa)
  unfold modulus
  calc
    _ = (δ * min x 1) * (δ*x) := by ring
    _ ≤ _ := mul_le_mul hh hy (mul_nonneg hδ hx)
      ((mul_nonneg hδ (le_min hx zero_le_one)).trans hh)

theorem contrast_upper (hx : 0 < x) (hy : 0 < y) :
    contrast x y ≤ max x y * modulus (distance x y) := by
  rw [contrast_eq hx hy]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (decay_upper _) (distance_nonneg x y))
    (le_max_of_le_left hx.le)

theorem contrast_lower (hx : 0 < x) (hy : 0 < y) :
    max x y * modulus (distance x y) ≤ 2 * contrast x y := by
  rw [contrast_eq hx hy]
  have hm := mul_le_mul_of_nonneg_right (decay_lower (distance_nonneg x y)) (distance_nonneg x y)
  exact (mul_le_mul_of_nonneg_left hm (le_max_of_le_left hx.le)).trans_eq (by ring)

end HardRelaxation

end FengWangKac.Boltzmann
