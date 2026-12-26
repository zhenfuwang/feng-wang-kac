import FengWangKac.ParallelIntegral
import FengWangKac.Dissipation
import FengWangKac.FluxRewrite

/-!
# Integrated first bound for the good region

Lemma 5.10 of Feng and Wang. We apply Young's inequality to the projected
part only. Its collision cost is controlled by the dissipation. The parallel
part is integrated by parts using the regular extension of the affine field.
-/

noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace

namespace FengWangKac

variable {N : ℕ} {F : Configuration N → ℝ} {P : Configuration N → Configuration N}
  {f : Velocity → ℝ} {G H K R c δ ε : ℝ}

namespace HasWeakRelativeScore

/-- Lemma 5.10 with the two error terms separated for Lemmas 5.11 and 5.12.
All weighted pairings are integrable as a consequence of the hypotheses. -/
theorem first_bound (hp : HasWeakRelativeScore F f P)
    (hN : 0 < N) (hF : Integrable F) (hn : 0 ≤ᵐ[volume] F)
    (hs : Function.support F ⊆ lowEnergy K N) (hi : Integrable f)
    (h : FluxBounds f G H) (hJ : ContDiff ℝ 1 (smallMeanFlux f R))
    (hc : 0 < c) (hm : MacroCoercive f c δ)
    (hgood : ∀ᵐ V ∂volume, F V ≠ 0 → V ∈ goodConfigurations f δ N)
    (hd : Integrable (dissipationDensity F P)) (hε : 0 < ε) :
    integratedFluxDefect F P (smallFlux f R) (smallMeanFlux f R) ≤
      ε * dissipation F P + parallelDefect f R F +
        1 / (4 * ε * c) * ((∫ V, testSquare (smallFluxTest f R) V * F V) / N) := by
  let A (i : Fin N) (V : Configuration N) := ⟪P V i, smallFluxTest f R V i⟫_ℝ * F V
  let B (i : Fin N) (V : Configuration N) := ⟪P V i, parallelFlux f R V i⟫_ℝ * F V
  let Q (V : Configuration N) := testSquare (smallFluxTest f R) V * F V
  let b := 1 / (4 * ε * c)
  have hibp := hp.parallel hN hF hs h.diff.continuous hJ hc hm hgood
  have hA (i : Fin N) : Integrable (A i) := hp.integrable_small_test_on_energy hs h hi hJ.continuous i
  have hB (i : Fin N) : Integrable (B i) := (hibp i).2.1
  have hQ : Integrable Q := by
    simp only [Q, testSquare, sum_mul]
    exact integrable_finset_sum _ fun i _ => h.integrable_smallSquare hi hJ.continuous hF hs i
  have h₁ := integrable_finset_sum univ fun i _ => hA i
  have h₂ := integrable_finset_sum univ fun i _ => hB i
  have h₃ := (hd.const_mul ε).add ((hQ.div_const (N : ℝ)).const_mul b)
  have he : (∫ V, -((∑ i, A i V) - ∑ i, B i V) / N) ≤
      ∫ V, ε * dissipationDensity F P V + b * (Q V / N) := by
    refine integral_mono_ae ((h₁.sub h₂).neg.div_const _) h₃ ?_
    filter_upwards [hn, hgood] with V hv hV
    by_cases hz : F V = 0
    · simp [A, B, Q, dissipationDensity, hz]
    have ht := hm.projected_bound hc hN (hV hz) hε (P V) (smallFluxTest f R V)
    simp only [projectedTest_apply, inner_sub_right, sum_sub_distrib] at ht
    change -((∑ i, A i V) - ∑ i, B i V) / N ≤ ε * dissipationDensity F P V + b * (Q V / N)
    simp only [A, B, Q, parallelFlux, ← sum_mul, ← sub_mul, dissipationDensity, ← mul_div_assoc,
      ← add_div, ← mul_assoc, ← add_mul, ← neg_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht hv) (Nat.cast_nonneg _)
  have hb : parallelDefect f R F = -(∑ i, ∫ V, B i V) / N := by
    unfold parallelDefect
    rw [← sum_neg_distrib]
    exact congrArg (fun x : ℝ => x / N) (sum_congr rfl fun i _ => (hibp i).2.2)
  rw [integral_div, integral_neg, integral_sub h₁ h₂, integral_finset_sum _ (fun i _ => hA i),
    integral_finset_sum _ (fun i _ => hB i), integral_add (hd.const_mul ε)
      ((hQ.div_const (N : ℝ)).const_mul b), integral_const_mul, integral_const_mul,
    integral_div] at he
  rw [hb]
  change -(∑ i, ∫ V, A i V) / N ≤ ε * (∫ V, dissipationDensity F P V) +
    (-(∑ i, ∫ V, B i V) / N) + b * ((∫ V, Q V) / N)
  rw [neg_sub, sub_div] at he
  rw [neg_div, neg_div]
  linarith only [he]

/-- The same estimate in the sum-of-integrals convention of the paper. -/
theorem first_bound_expanded (hp : HasWeakRelativeScore F f P)
    (hN : 0 < N) (hF : Integrable F) (hn : 0 ≤ᵐ[volume] F)
    (hs : Function.support F ⊆ lowEnergy K N) (hi : Integrable f)
    (h : FluxBounds f G H) (hJ : ContDiff ℝ 1 (smallMeanFlux f R))
    (hc : 0 < c) (hm : MacroCoercive f c δ)
    (hgood : ∀ᵐ V ∂volume, F V ≠ 0 → V ∈ goodConfigurations f δ N)
    (hd : Integrable (dissipationDensity F P)) (hε : 0 < ε) :
    integratedFluxDefect F P (smallFlux f R) (smallMeanFlux f R) ≤
      ε * dissipation F P +
        (∑ i, ∫ V, F V * (parallelDensity f R i V +
          1 / (4 * ε * c) * ((particleWeights V i)⁻¹ * ‖smallFluxTest f R V i‖ ^ 2))) / N := by
  refine (hp.first_bound hN hF hn hs hi h hJ hc hm hgood hd hε).trans_eq ?_
  have hQ := h.integrable_smallSquare hi hJ.continuous hF hs
  have hD := hp.parallel hN hF hs h.diff.continuous hJ hc hm hgood
  simp only [parallelDefect, testSquare, sum_mul]
  rw [integral_finset_sum _ (fun i _ => hQ i), add_assoc, ← mul_div_assoc, ← add_div,
    mul_sum, ← sum_add_distrib]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul, ← integral_add (hD i).1 ((hQ i).const_mul _)]
  exact integral_congr_ae (ae_of_all _ fun V => by dsimp only; ring)

end HasWeakRelativeScore
end FengWangKac
