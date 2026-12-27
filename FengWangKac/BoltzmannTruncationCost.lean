import FengWangKac.BoltzmannPowerLevel
import FengWangKac.BoltzmannLargeMass

/-! # Uniform costs of discarded coordinates and exceptional configurations -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}
variable {ν : Measure (Fin n → α)} [IsProbabilityMeasure ν]
variable {U V W : (Fin n → α) → ℝ} {I : Finset (Fin n)}
variable {T R L K : ℝ}

def massCost (g : α → ℝ) (T : ℝ) (x : Fin n → α) := (n:ℝ)⁻¹ * largeMass g T x ^ 2
def rareCost (g : α → ℝ) (T A : ℝ) (x : Fin n → α) :=
  (n:ℝ)^2 * (region g T A univ)ᶜ.indicator (fun _ => 1) x

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem Joint.mass_cost (hj : Joint ν g p A) (h : PowerWeight μ g p A) (hn : 0 < n) :
    Expected ν (massCost g (powerLevel n p)) (A+A^2) := by
  have hh := hj.large_square h (powerLevel_pos hn p)
  rw [powerLevel_rate h.power] at hh
  refine (hh.scale (inv_nonneg.mpr (Nat.cast_nonneg n))).trans ?_
  rw [mul_pow,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  exact le_of_eq (by field_simp)

omit [IsProbabilityMeasure ν] in
theorem Joint.rare_cost (hj : Joint ν g p A) (h : PowerWeight μ g p A) (hn : 0 < n) :
    Expected ν (rareCost g (powerLevel n p) A) (tailConstant p) :=
  ((hj.region_tail h (powerLevel_pos hn p)).scale (sq_nonneg (n:ℝ))).trans
    (tail_constant h.power hn)

omit [MeasurableSpace α] in
theorem massCost_nonneg (g : α → ℝ) (T : ℝ) (x : Fin n → α) : 0 ≤ massCost g T x :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sq_nonneg _)

omit [MeasurableSpace α] in
theorem rareCost_nonneg (g : α → ℝ) (T A : ℝ) (x : Fin n → α) : 0 ≤ rareCost g T A x :=
  mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

end FengWangKac.Boltzmann.Sums
