import FengWangKac.BoltzmannPairs
import FengWangKac.Exchangeable

/-! # First-marginal expectations and projection counting -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {V : Configuration n} {p : Pair} {z u : Velocity}
  {σ τ : Direction} {r s : ℝ}
variable {W : Rate} {F : Configuration n → ℝ} {f : Velocity → ℝ}

variable {k : Fin n} {G : Configuration n → ℝ}

def marginalMean (F : Configuration n → ℝ) (k : Fin n) (g : Velocity → ℝ) :=
  ∫ V, F V * g (V k)

theorem marginalMean_eq (hs : ExchangeableDensity F) (i j : Fin n) (g : Velocity → ℝ) :
    marginalMean F i g = marginalMean F j g := by
  let ρ := Equiv.swap i j
  rw [marginalMean,marginalMean,← (relabel_measurePreserving ρ).integral_comp'
    (fun V => F V * g (V i))]
  apply integral_congr_ae
  filter_upwards [hs ρ] with V hv
  simp only [relabel_apply,Function.comp_apply,hv,show ρ i = j from Equiv.swap_apply_left i j]

theorem marginal_integrable (hs : ExchangeableDensity F) {g : Velocity → ℝ}
    (hi : Integrable (fun V => F V * g (V i))) (j : Fin n) :
    Integrable (fun V => F V * g (V j)) := by
  let ρ := Equiv.swap i j
  apply ((relabel_measurePreserving ρ).integrable_comp_of_integrable hi).congr
  filter_upwards [hs ρ] with V hv
  simp only [relabel_apply,Function.comp_apply,hv,show ρ i = j from Equiv.swap_apply_left i j]

theorem sum_marginal (hs : ExchangeableDensity F) {g : Velocity → ℝ}
    (hi : Integrable (fun V => F V * g (V i))) :
    Integrable (fun V => F V * ∑ j, g (V j)) ∧
    (∫ V, F V * ∑ j, g (V j)) = n * marginalMean F i g := by
  simp_rw [Finset.mul_sum]
  have h (j : Fin n) (_ : j ∈ Finset.univ) := marginal_integrable hs hi j
  refine ⟨integrable_finset_sum _ h,?_⟩
  rw [integral_finset_sum _ h]
  change (∑ j, marginalMean F j g) = _
  simp_rw [fun j => marginalMean_eq hs j i g]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem pairs_add (A B : Fin n → Fin n → ℝ) :
    pairs (fun i j => A i j + B i j) = pairs A + pairs B := by
  have he (i j : Fin n) :
      (if i < j then A i j + B i j else 0) =
        (if i < j then A i j else 0) + (if i < j then B i j else 0) := by
    split <;> simp
  simp only [pairs,he,Finset.sum_add_distrib]

theorem pairs_sub (A B : Fin n → Fin n → ℝ) :
    pairs (fun i j => A i j - B i j) = pairs A - pairs B := by
  have he (i j : Fin n) :
      (if i < j then A i j - B i j else 0) =
        (if i < j then A i j else 0) - (if i < j then B i j else 0) := by
    split <;> simp
  simp only [pairs,he,Finset.sum_sub_distrib]

end FengWangKac.Boltzmann
