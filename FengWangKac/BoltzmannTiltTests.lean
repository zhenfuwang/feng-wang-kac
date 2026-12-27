import FengWangKac.BoltzmannTiltApprox

/-! # Measurability and boundedness of the matching tests at fixed population -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt
open Uniformization
variable {W W' W₀ : Rate} {γ ν₀ L₀ L₁ L₂ R₀ C₀ A₀ T₀ : ℝ} {β : ℝ → ℝ}
variable {V : Configuration n} {S : Set (Configuration n)}
variable {p₀ : Pair} {σ ω : Direction} {x₀ : State n}

theorem prod_test {α ι : Type*} [MeasurableSpace α] {Φ : ι → α → ℝ}
    (S : Finset ι) (ht : ∀ i, Test (Φ i)) :
    Test (fun x => ∏ i ∈ S, Φ i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Test.const (α := α) 1)
  | @insert i s hi ih =>
    simp_rw [prod_insert hi]
    exact (ht i).mul ih

theorem weighted_test {α : Type*} [MeasurableSpace α] {μ : Measure α} {F A : α → ℝ}
    (hi : Integrable F μ) (ht : Test A) : Integrable (fun x => F x * A x) μ := by
  obtain ⟨C,hC⟩ := ht.bound
  simpa only [mul_comm] using hi.bdd_mul ht.meas.aestronglyMeasurable
    ⟨C,fun x => (Real.norm_eq_abs _).trans_le (hC x)⟩

namespace Law
variable (h : Law f Q)
include h

theorem bulk_test (I : Finset (Fin n)) (τ : ℝ) : Test (bulk Q τ I) := by
  have he (e : Fin n × Fin n) :
      Test (fun X : Configuration n => edgeWeights (weightedPair n τ Q) X e) :=
    (Test.const (factor n τ)).mul (h.test.comp (continuous_extract e.1 e.2).measurable)
  exact Test.sum _ fun M => prod_test M he

theorem correction_test (n : ℕ) (ht : 0 ≤ τ) : Test (correction (n := n) Q τ) := by
  obtain ⟨C,hC⟩ := (h.bulk_test (Finset.univ : Finset (Fin n)) τ).bound
  refine ⟨(h.bulk_meas τ _).log,C,fun X => ?_⟩
  have hl := h.bulk_lower ht Finset.univ X
  have hp := one_pos.trans_le hl
  rw [correction,abs_of_nonneg (log_nonneg hl)]
  exact (log_le_sub_one_of_pos hp).trans ((sub_le_self _ zero_le_one).trans
    ((le_abs_self _).trans (hC X)))

theorem chance_test (ht : 0 ≤ τ) (i : Fin n) :
    Test (fun X : Configuration n => chance Q τ X i) :=
  ⟨h.chance_meas τ i,1,fun X => (abs_of_nonneg (h.chance_bounds ht X i).1).trans_le
    (h.chance_bounds ht X i).2⟩

theorem freePair_test (ht : 0 ≤ τ) (i j : Fin n) :
    Test (fun X : Configuration n => freePair Q τ X i j) :=
  ⟨(h.bulk_meas τ _).div (h.bulk_meas τ _),1,fun X =>
    (abs_of_pos (h.freePair_bounds ht X i j).1).trans_le (h.freePair_bounds ht X i j).2⟩

theorem birth_test (ht : 0 ≤ τ) (i j : Fin n) :
    Test (fun X : Configuration n => birth Q τ X i j) := by
  simp only [birth,div_eq_mul_inv]
  exact ((h.test.comp (continuous_extract i j).measurable).mul
    (h.freePair_test ht i j)).mul (Test.const _)

end Law

theorem Approx.compensation_test (h : Approx W L f Q T K) (ht : 0 ≤ τ) (i j : Fin n) :
    Test (compensation W L f Q τ i j) := by
  have hu : Test (fun X : Configuration n => (updated W L f (extract i j X))⁻¹) := by
    refine ⟨((updated_meas W L h.input).comp (continuous_extract i j).measurable).inv,
      2,fun X => ?_⟩
    rw [abs_of_pos (inv_pos.mpr (h.updated_pos _)),inv_le_comm₀ (h.updated_pos _) (by norm_num)]
    simpa using updated_lower h.clock h.density (extract i j X)
  simp only [show compensation W L f Q τ i j = fun X =>
    birth Q τ X i j * (updated W L f (extract i j X))⁻¹ from funext (fun _ => div_eq_mul_inv _ _)]
  exact (h.birth_test ht i j).mul hu

end Tilt

end Matching

end FengWangKac.Boltzmann
