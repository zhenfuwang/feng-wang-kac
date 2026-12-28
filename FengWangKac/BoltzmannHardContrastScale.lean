import FengWangKac.BoltzmannHardModulus

/-! # Comparing two entropy contrasts by their sizes and logarithmic differences -/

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

theorem compare (hx : 0 < x) (hy : 0 < y) (hu : 0 < u₀) (hv : 0 < v₀)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hK : 0 ≤ K)
    (hm : c * max x y ≤ K * max u₀ v₀) (hc : 0 ≤ c)
    (hd : δ * distance x y ≤ distance u₀ v₀) :
    c * δ^2 * contrast x y ≤ 2 * K * contrast u₀ v₀ := by
  have h₁ := modulus_scale hδ hδ' (distance_nonneg x y) hd
  have h₂ := mul_le_mul hm h₁
    (mul_nonneg (sq_nonneg _) (modulus_nonneg (distance_nonneg x y)))
    (mul_nonneg hK (le_max_of_le_left hu.le))
  calc
    _ ≤ c * δ^2 * (max x y * modulus (distance x y)) :=
      mul_le_mul_of_nonneg_left (contrast_upper hx hy) (by positivity)
    _ = c * max x y * (δ^2 * modulus (distance x y)) := by ring
    _ ≤ _ := h₂
    _ = K * (max u₀ v₀ * modulus (distance u₀ v₀)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (contrast_lower hu hv) hK).trans_eq (by ring)

theorem contrast_linear (hx : 0 < x) (hy : 0 < y) :
    contrast x y ≤ max x y * distance x y :=
  (contrast_upper hx hy).trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (distance_nonneg x y) (min_le_right _ _)) (le_max_of_le_left hx.le))

theorem contrast_quadratic (hx : 0 < x) (hy : 0 < y) :
    contrast x y ≤ max x y * distance x y ^ 2 := by
  refine (contrast_upper hx hy).trans (mul_le_mul_of_nonneg_left ?_ (le_max_of_le_left hx.le))
  rw [sq]
  exact mul_le_mul_of_nonneg_right (min_le_left _ _) (distance_nonneg x y)

theorem contrast_unit (hx : 0 < x) (hy : 0 < y) (h : 1 ≤ distance x y) :
    max x y ≤ 2 * contrast x y := by
  have he := contrast_lower hx hy
  rw [modulus,min_eq_right h,one_mul] at he
  exact (le_mul_of_one_le_right (le_max_of_le_left hx.le) h).trans he

end HardRelaxation

end FengWangKac.Boltzmann
