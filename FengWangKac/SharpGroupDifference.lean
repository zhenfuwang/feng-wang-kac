import FengWangKac.SharpGhostDominated
import FengWangKac.SharpGroupMoment

/-!
# The unweighted Hilbert moment of the independent difference
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {m n r : ℕ} {B C : ℝ}

variable [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : Fin n → α → E}

def copyCost (r : ℕ) := symCost r ^ (r:ℝ)⁻¹ * 2

theorem copyCost_pos (r : ℕ) : 0 < copyCost r :=
  mul_pos (rpow_pos_of_pos (symCost_pos r) _) zero_lt_two

def squareDiff (u : Fin n → α → E) (z : (Fin n → α) × (Fin n → α)) :=
  ‖value u z.1-value u z.2‖^2

theorem difference_moment (hr : 0 < r) (hm : StronglyMeasurable (value u))
    (h : Moment (law μ n) r (weight u) B) :
    Moment (doubleLaw μ n) r (squareDiff u) (copyCost r * B) := by
  have h₁ : Moment (doubleLaw μ n) r (fun z => weight u z.1) B :=
    h.pull measurePreserving_fst
  have h₂ : Moment (doubleLaw μ n) r (fun z => weight u z.2) B :=
    h.pull measurePreserving_snd
  have h₃ := h₁.add h₂ hr
  have hm' : Measurable (squareDiff u) :=
    ((hm.comp_measurable measurable_fst).sub
      (hm.comp_measurable measurable_snd)).norm.measurable.pow_const 2
  have hs (z : (Fin n → α) × (Fin n → α)) :
      (∑ s, squareDiff u (exchange s z)^r) ≤
        ∑ s, symCost r * (weight u (exchange s z).1 + weight u (exchange s z).2)^r := by
    simp only [squareDiff,exchange,weight_identity,sum_const,card_univ,nsmul_eq_mul,← mul_assoc]
    exact signed_difference (fun _ : Unit => u) z.1 z.2 () r
  obtain ⟨hi,hle⟩ := signed_domination (hm'.pow_const r).aemeasurable
    (ae_of_all _ fun _ => pow_nonneg (sq_nonneg _) _)
    (h₃.integ.const_mul (symCost r)) (ae_of_all _ hs)
  refine ⟨mul_nonneg (copyCost_pos r).le h.scale,ae_of_all _ (fun _ => sq_nonneg _),
    hm'.aemeasurable,hi,hle.trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h₃.bound (symCost_pos r).le).trans_eq ?_
  rw [copyCost,mul_assoc,← two_mul,mul_pow (symCost r ^ (r:ℝ)⁻¹),← rpow_natCast
    (symCost r ^ (r:ℝ)⁻¹),rpow_inv_rpow (symCost_pos r).le (by positivity)]

end FengWangKac.Sharp.Ghost
