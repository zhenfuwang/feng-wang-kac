import FengWangKac.BoltzmannMultiplicativeCost

/-! # The multiplicative bound for centered sums of pairs -/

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
open InformationTheory

def productConstant (p A : ℝ) :=
  1 + |productCost p A 0| + |productCost p A 1 - productCost p A 0|

theorem productConstant_pos (p A : ℝ) : 0 < productConstant p A := by
  unfold productConstant; positivity

theorem productCost_le (p A : ℝ) (hD : 0 ≤ D) :
    productCost p A D ≤ productConstant p A * (1+D) := by
  have ha : productCost p A D =
      productCost p A 0 + (productCost p A 1 - productCost p A 0)*D := by
    unfold productCost smallCost splitCost quadraticCost linearCost
    ring
  rw [ha,mul_add,mul_one]
  unfold productConstant
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ hD)
  · linarith only [le_abs_self (productCost p A 0),abs_nonneg (productCost p A 1 - productCost p A 0)]
  · exact (le_abs_self _).trans (le_add_of_nonneg_left (by positivity))

/-- The correlated law only enters through its entropy and its moments on
subsets of distinct labels. No symmetry assumption on that law is used. -/
theorem multiplicative (hn : 2 ≤ n) (hc : Centered μ H) (hb : ProductBound H g)
    (h : PowerWeight μ g p A) (hj : Joint ν g p A) (hk : klDiv ν (law μ n) ≠ ∞) :
    Expected ν (fun x => |stat n H x|)
      (productConstant p A * (1 + (klDiv ν (law μ n)).toReal)) := by
  obtain ⟨K,hK,he⟩ := hc.every_row h hb
  have hh := (hK.estimate hn hk hj).trans (productCost_le p A ENNReal.toReal_nonneg)
  refine hh.mono_ae (stat_abs_meas hc.measurable n n) (ae_of_all _ fun _ => abs_nonneg _) ?_
  filter_upwards [(he n).filter_mono (klDiv_ne_top_iff.mp hk).1.ae_le] with x hx
  exact (congrArg abs hx).le

/-- The same estimate with arbitrary relative entropy, including singular
laws. It uses a nonnegative integral and extended real arithmetic. -/
theorem multiplicative_extended (hn : 2 ≤ n) (hc : Centered μ H) (hb : ProductBound H g)
    (h : PowerWeight μ g p A) (hj : Joint ν g p A) :
    (∫⁻ x, ENNReal.ofReal |stat n H x| ∂ν) ≤
      ENNReal.ofReal (productConstant p A) * (1 + klDiv ν (law μ n)) := by
  by_cases hk : klDiv ν (law μ n) = ∞
  · rw [hk,add_top,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (productConstant_pos p A)).ne']
    exact le_top
  have hh := multiplicative hn hc hb h hj hk
  rw [← ofReal_integral_eq_lintegral_ofReal hh.integrable
    (ae_of_all _ fun _ => abs_nonneg _)]
  refine (ENNReal.ofReal_le_ofReal hh.le).trans_eq ?_
  rw [ENNReal.ofReal_mul (productConstant_pos p A).le,
    ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,ENNReal.ofReal_one,ENNReal.ofReal_toReal hk]

end FengWangKac.Boltzmann.Sums
