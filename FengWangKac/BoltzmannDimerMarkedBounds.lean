import FengWangKac.BoltzmannDimerMajorant

/-! # Coupled bounds for the two possible positions of the marked labels -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal

namespace Dimer
variable {D : Dimer N}

variable (D) (μ) [IsProbabilityMeasure μ]

theorem marked_bounds (hN : 0 < N) (hs : 0 ≤ s) (m : ℕ) :
    (∀ x y, D.seriesC μ s m x y ≤ D.seriesA μ s m *
      (D.path μ s m x * D.path μ s m y + (N:ℝ)⁻¹ * D.even μ s m x y)) ∧
    (∀ x y, D.seriesD μ s m x y ≤ D.seriesA μ s m *
      (D.path μ s m x * D.path μ s m y + (N:ℝ)⁻¹ * D.odd μ s m x y)) := by
  induction m with
  | zero =>
    simp only [D.seriesA_base μ,D.seriesC_base μ,D.seriesD_base μ,D.path_init μ,
      D.even_init μ,D.odd_init μ,mul_zero,add_zero,one_mul,edge,le_refl,implies_true,and_self]
  | succ m ih =>
    constructor
    · intro x y
      have he (z : Velocity) : D.seriesD μ s m y z ≤ D.seriesA μ s m *
          (D.path μ s m z * D.path μ s m y + (N:ℝ)⁻¹ * D.odd μ s m z y) := by
        rw [D.odd_symm μ s m z y,mul_comm (D.path μ s m z)]
        exact ih.2 y z
      have h := D.advance μ hN hs m x y (F := fun z => D.seriesD μ s m y z)
        (G := fun z => D.odd μ s m z y)
        ((D.seriesD_test μ s m).comp (measurable_const.prodMk measurable_id))
        ((D.odd_test μ s m).comp (measurable_id.prodMk measurable_const))
        (fun z => D.odd_nonneg μ hs m z y) he (c := 0) (r := D.even μ s (m+1) x y)
        (by rw [zero_add,D.even_step μ])
      rw [D.seriesC_step μ hN]
      simpa only [mul_zero,zero_mul,add_zero] using h
    intro x y
    rw [D.seriesD_step μ hN,edge]
    refine D.advance μ hN hs m x y (G := fun z => D.even μ s m z y)
      ((D.seriesC_test μ s m).comp (measurable_id.prodMk measurable_const))
      ((D.even_test μ s m).comp (measurable_id.prodMk measurable_const))
      (fun z => D.even_nonneg μ hs m z y) (fun z => ih.1 z y) ?_
    rw [D.odd_step μ]
    exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg hs _) (D.chain_nonneg μ _ _ _))

end Dimer

end Matching

end FengWangKac.Boltzmann
