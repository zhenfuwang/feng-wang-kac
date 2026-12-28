import FengWangKac.BoltzmannCoerciveRatios

/-! # Estimating a single outgoing contribution in a balanced collision -/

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

/-- At high energy both outgoing densities must be small. The exponential
and linear conditions correspond to the two ranges of the logarithmic gap. -/
structure Small (B δ ρ x y : ℝ) : Prop where
  left : 0 < x
  right : 0 < y
  exponential : exp (δ*B) * max x y ≤ ρ
  linear : B * max x y ≤ ρ

theorem outgoing_control (hx : 0 < x) (hy : 0 < y)
    (hv : Small B δ ρ v₀ v₁) (hw : Small B δ ρ w₀ w₁) (hc : 0 ≤ c)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hr : 0 ≤ ρ)
    (h : c * max x y ≤ exp (δ*B) * max (v₀*w₀) (v₁*w₁))
    (hd : δ*distance x y ≤ distance v₀ v₁) :
    c*δ^2*contrast x y ≤ 2*ρ*contrast v₀ v₁ := by
  refine compare hx hy hv.left hv.right hδ hδ' hr (h.trans ?_) hc hd
  refine (mul_le_mul_of_nonneg_left (product_max hv.left hv.right hw.left hw.right)
    (exp_pos _).le).trans ?_
  rw [mul_left_comm,mul_comm ρ]
  exact mul_le_mul_of_nonneg_left hw.exponential (le_max_of_le_left hv.left.le)

theorem outgoing_deficit (hx : 0 < x) (hy : 0 < y)
    (hv : Small B δ ρ v₀ v₁) (hw : Small B δ ρ w₀ w₁) (hc : 0 ≤ c)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hr : 0 ≤ ρ) (hB : distance x y ≤ B)
    (h : c * max x y ≤ v₁*w₁) (hd : 1 ≤ distance v₀ v₁) :
    c*δ^2*contrast x y ≤ 2*ρ*contrast v₀ v₁ := by
  have hb := (distance_nonneg _ _).trans hB
  have h₁ : δ^2 ≤ 1 := by nlinarith
  calc
    _ ≤ c*1*contrast x y := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₁ hc) (contrast_nonneg hx hy)
    _ ≤ c * (max x y * B) := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left ((contrast_linear hx hy).trans
        (mul_le_mul_of_nonneg_left hB (le_max_of_le_left hx.le))) hc
    _ ≤ (v₁*w₁)*B := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h hb
    _ = (B*w₁)*v₁ := by ring
    _ ≤ ρ * (2*contrast v₀ v₁) := mul_le_mul
      ((mul_le_mul_of_nonneg_left (le_max_right _ _) hb).trans hw.linear)
      ((le_max_right _ _).trans (contrast_unit hv.left hv.right hd)) hv.right.le hr
    _ = _ := by ring

end HardRelaxation

end FengWangKac.Boltzmann
