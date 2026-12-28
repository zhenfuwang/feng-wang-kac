import FengWangKac.BoltzmannCoerciveSplit

/-! # A small production discrepancy compares the masses of the two pairs -/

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

theorem exp_ratio (hx : 0 < x) (hy : 0 < y) (h : distance x y ≤ B) :
    x ≤ exp B * y := by
  have he := (le_abs_self (log x-log y)).trans h
  have ht : log x ≤ B + log y := sub_le_iff_le_add.mp he
  simpa only [exp_log hx,exp_add,exp_log hy] using exp_le_exp.mpr ht

theorem partner_max (hu : c ≤ u₀) (hu' : c ≤ u₁) (hx : 0 < x) (hy : 0 < y) :
    c * max x y ≤ max (x*u₀) (y*u₁) := by
  rcases le_total y x with h|h
  · rw [max_eq_left h,mul_comm]
    exact le_max_of_le_left (mul_le_mul_of_nonneg_left hu hx.le)
  rw [max_eq_right h,mul_comm]
  exact le_max_of_le_right (mul_le_mul_of_nonneg_left hu' hy.le)

theorem ratio_max (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : distance x y ≤ B) :
    max x z ≤ exp B * max y z := by
  refine max_le ((exp_ratio hx hy h).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (exp_pos _).le)) ?_
  exact (le_max_right y z).trans (le_mul_of_one_le_left (le_max_of_le_right hz.le)
    (one_le_exp_iff.mpr ((distance_nonneg _ _).trans h)))

theorem product_max (hv : 0 < v₀) (hv' : 0 < v₁) (hw : 0 < w₀) (hw' : 0 < w₁) :
    max (v₀*w₀) (v₁*w₁) ≤ max v₀ v₁ * max w₀ w₁ :=
  max_le (mul_le_mul (le_max_left _ _) (le_max_left _ _) hw.le (le_max_of_le_left hv.le))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) hw'.le (le_max_of_le_right hv'.le))

end HardRelaxation

end FengWangKac.Boltzmann
