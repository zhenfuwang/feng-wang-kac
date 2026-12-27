import FengWangKac.BoltzmannEntropySum
import FengWangKac.BoltzmannExtendedCost

/-! # The static entropy production identity in Section 2 -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {V : Configuration n} {p : Pair} {z u : Velocity}
  {σ τ : Direction} {r s : ℝ}
variable {W : Rate} {F : Configuration n → ℝ} {f : Velocity → ℝ}

variable {k : Fin n} {G : Configuration n → ℝ}

open scoped ENNReal

def normalization (n : ℕ) := (n:ℝ)⁻¹ * ((n:ℝ)-1)⁻¹

theorem normalization_pos (hn : 2 ≤ n) : 0 < normalization n := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  exact mul_pos (inv_pos.mpr (by linarith)) (inv_pos.mpr (by linarith))

def production (W : Rate) (F : Configuration n → ℝ) (f : Velocity → ℝ) (k : Fin n) :=
  normalization n * pairs (logPair W F (tensorDensity f)) -
    marginalMean F k (projection W f)

def dissipation (W : Rate) (F : Configuration n → ℝ) (f : Velocity → ℝ) :=
  normalization n * pairs (costPair W F (tensorDensity f))

def extendedDissipation (W : Rate) (F : Configuration n → ℝ) (f : Velocity → ℝ) :=
  ENNReal.ofReal (normalization n) * ∑ i : Fin n, ∑ j : Fin n, if h : i < j then
    (W.particle h.ne).totalCost F (tensorDensity f) else 0

theorem costPair_nonneg (hi : FiniteProduction W F f k) (hf : PositiveDensity f)
    (hp : ∀ᵐ V ∂volume, 0 ≤ F V) (h : i ≠ j) :
    0 ≤ costPair W F (tensorDensity f) i j := by
  rw [costPair_eq W _ _ h]
  exact (hi.pair i j h).cost_nonneg hp (tensorDensity_pos hf.pos)

theorem dissipation_nonneg (hi : FiniteProduction W F f k) (hf : PositiveDensity f)
    (hp : ∀ᵐ V ∂volume, 0 ≤ F V) (hn : 2 ≤ n) : 0 ≤ dissipation W F f := by
  refine mul_nonneg (normalization_pos hn).le
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
  split
  · next h => exact costPair_nonneg hi hf hp h.ne
  exact le_rfl

theorem extendedDissipation_eq (hi : FiniteProduction W F f k) (hf : PositiveDensity f)
    (hp : ∀ᵐ V ∂volume, 0 ≤ F V) (hn : 2 ≤ n) :
    extendedDissipation W F f = ENNReal.ofReal (dissipation W F f) := by
  have hh (i j : Fin n) (_ : j ∈ Finset.univ) :
      0 ≤ if i < j then costPair W F (tensorDensity f) i j else 0 := by
    split
    · next h => exact costPair_nonneg hi hf hp h.ne
    exact le_rfl
  rw [extendedDissipation,dissipation,ENNReal.ofReal_mul (normalization_pos hn).le,
    pairs,ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (hh i))]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (hh i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i < j
  · rw [dif_pos h,if_pos h,costPair_eq W _ _ h.ne]
    exact (hi.pair i j h.ne).cost_eq hp (tensorDensity_pos hf.pos)
  rw [dif_neg h,if_neg h,ENNReal.ofReal_zero]

/-- The finite identity includes all support and integrability conditions. -/
theorem entropy_identity (hn : 2 ≤ n) (hf : PositiveDensity f) (hs : ExchangeableDensity F)
    (hi : FiniteProduction W F f k) :
    production W F f k = -dissipation W F f +
      (n:ℝ)⁻¹ * ∫ V, F V * pairAverage (centered W f) V := by
  have h : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [production,dissipation,normalization,(hi.centered_sum hf hn hs).2,
    mul_sub (n:ℝ)⁻¹,inv_mul_cancel_left₀ h]
  ring

end FengWangKac.Boltzmann
