import FengWangKac.BoltzmannTiltPairTest
import FengWangKac.BoltzmannGeneratorBound
import FengWangKac.BoltzmannEntropySum
import FengWangKac.BoltzmannMasterTest

/-! # Summing the clock comparison over unordered collision pairs -/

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

def jumpCost (Q T : Pair → ℝ) (τ K : ℝ) (X : Configuration n) (i j : Fin n) :=
  birth Q τ X i j + (expense Q T τ K i j X - 1)

def flux (W : Rate) (F : Configuration n → ℝ) (f : Velocity → ℝ) :=
  ((n:ℝ)-1)⁻¹ * pairs (logPair W F (tensorDensity f))

theorem pairs_one (n : ℕ) :
    pairs (fun _ _ : Fin n => (1:ℝ)) = ((n:ℝ)-1)*n/2 := by
  have he := pair_projection (fun _ : Fin n => (1:ℝ)/2)
  norm_num [nsmul_eq_mul] at he
  rw [he]
  ring

theorem jumpCost_sum (Q T : Pair → ℝ) (τ K : ℝ) (X : Configuration n) :
    pairs (jumpCost Q T τ K X) =
      pairs (birth Q τ X) +
        (2*(1+2*K)*(((n:ℝ)-1) * count Q τ X) +
          pairs (fun i j => T (extract i j X)) - ((n:ℝ)-1)*n/2) := by
  unfold jumpCost expense
  rw [Boltzmann.pairs_add,Boltzmann.pairs_sub,Boltzmann.pairs_add,
    ← pairs_mul,pair_projection,pairs_one]
  rfl

theorem Approx.jumpCost_bound (h : Approx W L f Q T K) (hn : 2 ≤ n)
    (hτ : τ ∈ Icc (0:ℝ) (1/2)) (X : Configuration n) :
    ((n:ℝ)-1)⁻¹ * L * pairs (jumpCost Q T τ K X) ≤
      speed n L * growth Q τ X + L*(1+4*n*τ) +
        L*(2*(1+2*K)*count Q τ X + pairAverage T X) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (n:ℝ)-1 ≠ 0 := by linarith
  have hh := h.physical_growth hn h.clock.positive.le hτ.1 hτ.2 X
  rw [jumpCost_sum,pairAverage]
  refine le_trans (le_of_eq ?_) (add_le_add (add_le_add hh (le_refl _)) (le_refl _))
  field_simp
  ring

namespace Approx

variable (h : Approx W L f Q T K)
include h

theorem cost_integrable (hi : Integrable F) (ht : 0 ≤ τ) (i j : Fin n)
    (he : Integrable (fun X => F X * T (extract i j X))) :
    Integrable (fun X => F X * jumpCost Q T τ K X i j) := by
  simp only [jumpCost,mul_add]
  exact (weighted_test hi (h.birth_test ht i j)).add (h.expense_integrable hi ht i j he)

theorem sum_test (hn : 2 ≤ n) (hτ : τ ∈ Icc (0:ℝ) (1/2))
    (hi : Integrable F) (hf : ∀ᵐ X ∂volume, 0 ≤ F X)
    (hc : FiniteProduction W F f k)
    (he : ∀ i j, i < j → Integrable (fun X => F X * T (extract i j X))) :
    flux W F f - expectation F (master W (correction Q τ)) ≤
      ((n:ℝ)-1)⁻¹ * L * expectation F (fun X => pairs (jumpCost Q T τ K X)) := by
  obtain ⟨C,hC⟩ := (h.correction_test n hτ.1).bound
  have hv {i j : Fin n} := step_test_integrable (i := i) (j := j) h.clock.bounded hi (h.correction_test n hτ.1).meas.aestronglyMeasurable
    (C := C) (fun V => (Real.norm_eq_abs _).trans_le (hC V))
  have hj := integral_pairs (H := fun i j X => F X * jumpCost Q T τ K X i j)
    (fun i j hij => h.cost_integrable hi hτ.1 i j (he i j hij))
  unfold flux expectation
  rw [pairing_formula W _ F (fun i j hij => hv hij),← mul_sub,← Boltzmann.pairs_sub,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (partner_nonneg hn)
  simp_rw [pairs_mul _ (F _)]
  rw [hj,pairs_mul]
  refine pairs_mono fun i j hij => ?_
  simp_rw [jumpCost,mul_add (F _)]
  exact h.pair_test hτ hij.ne hi hf (hc.pair i j hij.ne) (he i j hij)

end Approx

end Tilt

end Matching

end FengWangKac.Boltzmann
