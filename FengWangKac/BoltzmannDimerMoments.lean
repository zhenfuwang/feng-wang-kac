import FengWangKac.BoltzmannDimerTests

/-! # Four quadratic moments of matching weights with marked vertices -/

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

variable (D) (μ) (I : Finset (Fin n))

def squareMass := ∫ X, D.Z I X * D.Z I X ∂law μ n

def mixed (x : Velocity) := ∫ X, D.oneRoot I x X * D.Z I X ∂law μ n

def separate (x y : Velocity) :=
  ∫ X, D.oneRoot I x X * D.oneRoot I y X ∂law μ n

def together (x y : Velocity) :=
  ∫ X, D.twoRoots I x y X * D.Z I X ∂law μ n

theorem one_nonneg (x : Velocity) (X : Configuration n) : 0 ≤ D.oneRoot I x X :=
  add_nonneg (mul_nonneg (D.positive _).le (D.Z_pos _ _).le)
    (sum_nonneg fun _ _ => mul_nonneg (D.edge_nonneg _) (D.Z_pos _ _).le)

theorem two_nonneg (x y : Velocity) (X : Configuration n) : 0 ≤ D.twoRoots I x y X :=
  add_nonneg (add_nonneg (mul_nonneg (D.positive _).le (D.one_nonneg _ _ _))
    (mul_nonneg (D.edge_nonneg _) (D.Z_pos _ _).le))
    (sum_nonneg fun _ _ => mul_nonneg (D.edge_nonneg _) (D.one_nonneg _ _ _))

theorem squareMass_nonneg : 0 ≤ D.squareMass μ I :=
  integral_nonneg fun _ => mul_self_nonneg _

theorem mixed_nonneg (x : Velocity) : 0 ≤ D.mixed μ I x :=
  integral_nonneg fun _ => mul_nonneg (D.one_nonneg _ _ _) (D.Z_pos _ _).le

theorem separate_nonneg (x y : Velocity) : 0 ≤ D.separate μ I x y :=
  integral_nonneg fun _ => mul_nonneg (D.one_nonneg _ _ _) (D.one_nonneg _ _ _)

theorem together_nonneg (x y : Velocity) : 0 ≤ D.together μ I x y :=
  integral_nonneg fun _ => mul_nonneg (D.two_nonneg _ _ _ _) (D.Z_pos _ _).le

variable [IsProbabilityMeasure μ]

theorem mixed_test : Test (D.mixed μ I) :=
  ((D.one_test I (measurable_fst (β := Configuration n)) measurable_snd).mul
    ((D.Z_test I).comp measurable_snd)).int _

theorem separate_test : Test (fun p : Pair => D.separate μ I p.1 p.2) :=
  ((D.one_test I (measurable_fst.comp measurable_fst) measurable_snd).mul
    (D.one_test I (measurable_snd.comp measurable_fst) measurable_snd)).int _

theorem together_test : Test (fun p : Pair => D.together μ I p.1 p.2) :=
  ((D.two_test I (measurable_fst.comp measurable_fst)
    (measurable_snd.comp measurable_fst) measurable_snd).mul
    ((D.Z_test I).comp measurable_snd)).int _

theorem squareMass_empty : D.squareMass μ (∅ : Finset (Fin n)) = 1 := by
  simp [squareMass,Z_empty]

variable {I}

theorem squareMass_erase (hi : i ∈ I) :
    D.squareMass μ I = ∫ z, D.separate μ (I.erase i) z z ∂μ := by
  rw [squareMass,refresh i ((D.Z_test I).mul (D.Z_test I))]
  simp_rw [D.Z_update hi,separate]

end Dimer

end Matching

end FengWangKac.Boltzmann
