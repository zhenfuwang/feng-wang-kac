import FengWangKac.BoltzmannDimerMix

/-! # Every cell contributes at most one unit to the integrated error -/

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
variable {ι : Type*} [Fintype ι] {J₀ : Set Velocity} {δ₀ : ℝ}

variable [IsProbabilityMeasure μ]

theorem cut_test {Ω : Type*} [MeasurableSpace Ω] {F : Ω → ℝ}
    {S : Set Ω} (hS : MeasurableSet S) (hf : Test F) : Test (S.indicator F) := by
  obtain ⟨C,hC⟩ := hf.bound
  refine ⟨hf.meas.indicator hS,C,fun x => ?_⟩
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
    exact hC _
  rw [Set.indicator_of_notMem hx,abs_zero]
  exact (abs_nonneg _).trans (hC x)

def cellMass (D : Dimer N) (μ : Measure Velocity) (j : ℕ) (J : Set Velocity)
    (x : Velocity) := (μ.real J)⁻¹ * ∫ z in J, D.chain μ j z x ∂μ

theorem cellMass_repr (D : Dimer N) (μ : Measure Velocity) (j : ℕ)
    (hJ : MeasurableSet J₀) (x : Velocity) :
    D.cellMass μ j J₀ x = (μ.real J₀)⁻¹ *
      ∫ z, (Prod.snd ⁻¹' J₀).indicator (fun p : Pair => D.chain μ j p.2 p.1) (x,z) ∂μ := by
  rw [cellMass,← integral_indicator hJ]
  exact congrArg (fun r => (μ.real J₀)⁻¹ * r) (integral_congr_ae (ae_of_all _ fun z =>
    by by_cases hz : z ∈ J₀ <;> simp [Set.indicator,Set.mem_preimage,hz]))

theorem cellMass_test (D : Dimer N) (μ : Measure Velocity) [IsProbabilityMeasure μ]
    (j : ℕ) (hJ : MeasurableSet J₀) : Test (D.cellMass μ j J₀) := by
  rw [funext (D.cellMass_repr μ j hJ)]
  exact (Test.const _).mul ((cut_test (hJ.preimage measurable_snd)
    ((D.chain_test μ j).comp measurable_swap)).int μ)

theorem RowBound.cellMass_le (h : D.RowBound μ) (j : ℕ) (hJ : MeasurableSet J₀) :
    (∫ x, D.cellMass μ j J₀ x ∂μ) ≤ 1 := by
  have ht := cut_test (hJ.preimage measurable_snd) ((D.chain_test μ j).comp measurable_swap)
  simp_rw [D.cellMass_repr μ j hJ]
  let F := fun x z => (Prod.snd ⁻¹' J₀).indicator
    (fun p : Pair => D.chain μ j p.2 p.1) (x,z)
  have hf : Integrable (Function.uncurry F) (μ.prod μ) := ht.integ _
  rw [integral_const_mul,integral_integral_swap (f := F) hf]
  unfold F
  have he : (∫ z, ∫ x, (Prod.snd ⁻¹' J₀).indicator
      (fun p : Pair => D.chain μ j p.2 p.1) (x,z) ∂μ ∂μ) ≤ μ.real J₀ := by
    have hu := hf.integral_prod_right
    rw [← mul_one (μ.real J₀),← smul_eq_mul,← setIntegral_const,← integral_indicator hJ]
    refine integral_mono hu ((integrable_const _).indicator hJ) fun z => ?_
    by_cases hz : z ∈ J₀
    · simpa [F,Set.indicator,Set.mem_preimage,hz,D.chain_symm μ j z] using h.chain_mass j z
    simp [Set.indicator,Set.mem_preimage,hz]
  refine (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr measureReal_nonneg)).trans ?_
  rcases eq_or_ne (μ.real J₀) 0 with hz|hz
  · simp [hz]
  rw [inv_mul_cancel₀ hz]

end Dimer

end Matching

end FengWangKac.Boltzmann
