import FengWangKac.FluxRewritePair

/-!
# Rewriting the integrated defect in terms of the relative score

Lemma 4.2 of Feng and Wang. The two directed contributions of each
unordered pair give the full ordered sum. Diagonal fluxes vanish, so
the resulting average contains exactly N terms for every particle.
-/

noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace

namespace FengWangKac

variable {N : ℕ} {F : Configuration N → ℝ} {f : Velocity → ℝ}
  {P : Configuration N → Configuration N} {K G H : ℝ}

/-- Empirical interaction minus the corresponding averaged field. -/
def fluxDifference (T : Velocity → Velocity → Velocity) (J : Velocity → Velocity)
    (V : Configuration N) (i : Fin N) :=
  (N : ℝ)⁻¹ • ∑ j, T (V i) (V j) - J (V i)

/-- The signed, normalized score pairing used for both parts of Definition 4.3. -/
def integratedFluxDefect (F : Configuration N → ℝ) (P : Configuration N → Configuration N)
    (T : Velocity → Velocity → Velocity) (J : Velocity → Velocity) :=
  -(∑ i, ∫ V, ⟪P V i, fluxDifference T J V i⟫_ℝ * F V) / N

theorem fluxDifference_pairing (T : Velocity → Velocity → Velocity) (J : Velocity → Velocity)
    (V p : Configuration N) (i : Fin N) (a : ℝ) :
    ⟪p i, fluxDifference T J V i⟫_ℝ * a =
      (∑ j, ⟪p i, T (V i) (V j)⟫_ℝ * a) / N - ⟪p i, J (V i)⟫_ℝ * a := by
  rw [fluxDifference, inner_sub_right, real_inner_smul_right, inner_sum, sub_mul, mul_assoc,
    sum_mul, div_eq_inv_mul]

private theorem sum_forward_reverse (d : Fin N → Fin N → ℝ) (hd : ∀ i, d i i = 0) :
    (∑ i, ∑ j ∈ Ioi i, (d i j + d j i)) = ∑ i, ∑ j, d i j := by
  have he (i : Fin N) : Ioi i = univ.filter (fun j => i < j) := by ext; simp
  simp only [he, sum_add_distrib, sum_filter]
  rw [sum_comm (f := fun i j => if i < j then d j i else 0), ← sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [← sum_add_distrib]
  refine sum_congr rfl (fun j _ => ?_)
  rcases lt_trichotomy i j with h|h|h
  · simp [h, not_lt.mpr h.le]
  · simp [h, hd]
  · simp [h, not_lt.mpr h.le]

private def directedTerm (f : Velocity → ℝ) (F : Configuration N → ℝ)
    (i j : Fin N) (V : Configuration N) :=
  if i = j then 0 else directedDefect f (V i) (V j) * F V

private theorem defect_ordered (f : Velocity → ℝ) (F : Configuration N → ℝ)
    (V : Configuration N) :
    meanFieldDefect f V * F V =
      (∑ i, ∑ j, directedTerm f F i j V) / (N : ℝ) ^ 2 -
      (∑ i, meanDefect f (V i) * F V) / N := by
  rw [meanFieldDefect, sub_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, sum_mul, sum_mul,
    ← sum_forward_reverse (fun i j => directedTerm f F i j V) (by simp [directedTerm])]
  congr 2
  refine sum_congr rfl (fun i _ => ?_)
  rw [sum_mul]
  refine sum_congr rfl (fun j hj => ?_)
  have hn := (mem_Ioi.mp hj).ne
  simp only [directedTerm, if_neg hn, if_neg hn.symm, pairDefect, add_mul]

/-- The defect rewrite with integrability of individual directed defects explicit. -/
theorem HasWeakRelativeScore.integratedDefect_eq (hp : HasWeakRelativeScore F f P)
    (hF : Integrable F) (hs : Function.support F ⊆ lowEnergy K N)
    (hg : ContDiff ℝ 1 (logGradient f)) (h : FluxBounds f G H)
    (hJ : ContDiff ℝ 1 (meanFlux f))
    (hi : ∀ i j : Fin N, i ≠ j → Integrable (fun V => directedDefect f (V i) (V j) * F V)) :
    integratedDefect f F = integratedFluxDefect F P (collisionFlux f) (meanFlux f) := by
  let A (i j : Fin N) (V : Configuration N) := ⟪P V i, collisionFlux f (V i) (V j)⟫_ℝ * F V
  let B (i : Fin N) (V : Configuration N) := ⟪P V i, meanFlux f (V i)⟫_ℝ * F V
  let D (i : Fin N) (V : Configuration N) := meanDefect f (V i) * F V
  have hc (i j : Fin N) : Integrable (directedTerm f F i j) ∧
      (∫ V, directedTerm f F i j V) = -(∫ V, A i j V) := by
    unfold directedTerm
    by_cases hij : i = j
    · subst j
      simp [A]
    · simpa only [if_neg hij, A] using
        And.intro (hi i j hij) (hp.directed hs hg h hij (hi i j hij))
  have hm := hp.mean hF hs hg.continuous hJ
  have hD (i : Fin N) : Integrable (D i) := (hm i).1
  have hB (i : Fin N) : Integrable (B i) := (hm i).2.1
  have hA (i j : Fin N) : Integrable (A i j) := hp.integrable_collision hs h i j
  have hc' (i : Fin N) : Integrable (fun V => ∑ j, directedTerm f F i j V) :=
    integrable_finset_sum _ fun j _ => (hc i j).1
  have hpairs : (∫ V, ∑ i, ∑ j, directedTerm f F i j V) =
      -(∑ i, ∑ j, ∫ V, A i j V) := by
    rw [integral_finset_sum _ (fun i _ => hc' i), ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum _ (fun j _ => (hc i j).1), ← sum_neg_distrib]
    exact sum_congr rfl fun j _ => (hc i j).2
  have hmean : (∫ V, ∑ i, D i V) = -(∑ i, ∫ V, B i V) := by
    rw [integral_finset_sum _ (fun i _ => hD i), ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => (hm i).2.2
  have hpairing (i : Fin N) :
      (∫ V, ⟪P V i, fluxDifference (collisionFlux f) (meanFlux f) V i⟫_ℝ * F V) =
        (∑ j, ∫ V, A i j V) / N - (∫ V, B i V) := by
    simp_rw [fluxDifference_pairing]
    rw [integral_sub ((integrable_finset_sum _ fun j _ => hA i j).div_const _) (hB i),
      integral_div, integral_finset_sum _ (fun j _ => hA i j)]
  unfold integratedDefect integratedFluxDefect
  simp_rw [defect_ordered, hpairing]
  rw [integral_sub ((integrable_finset_sum _ fun i _ => hc' i).div_const _)
    ((integrable_finset_sum _ fun i _ => hD i).div_const _), integral_div, integral_div,
    hpairs, hmean, sum_sub_distrib, ← sum_div]
  ring

end FengWangKac
