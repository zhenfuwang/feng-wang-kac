import FengWangKac.SharpGoodCost

/-!
# Integrating the projected pairing using the weak score

The regular affine part uses the original integration by parts.
Only the perpendicular term changes.
-/

noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace

namespace FengWangKac

variable {N : ℕ} {F : Configuration N → ℝ} {P : Configuration N → Configuration N}
  {f : Velocity → ℝ} {G H K R c δ ε : ℝ}

namespace Sharp

theorem integrate_projected (hp : HasWeakRelativeScore F f P)
    (hN : 0 < N) (hF : Integrable F) (hn : 0 ≤ᵐ[volume] F)
    (hs : Function.support F ⊆ lowEnergy K N) (hi : Integrable f)
    (h : FluxBounds f G H) (hJ : ContDiff ℝ 1 (smallMeanFlux f R))
    (hc : 0 < c) (hm : MacroCoercive f c δ)
    (hgood : ∀ᵐ V ∂volume, F V ≠ 0 → V ∈ goodConfigurations f δ N)
    (hd : Integrable (dissipationDensity F P)) {U : Configuration N → ℝ}
    (hiU : Integrable (fun V => U V * F V))
    (hsharp : ∀ V ∈ lowEnergy K N, c ≤ (∑ i, particleWeights V i)/N →
      c ≤ covarianceKappa (particleWeights V) (centered (particleWeights V) V) →
      ∀ p, -(∑ i, ⟪p i,projectedTest V (smallFluxTest f R V) i⟫_ℝ) ≤
        ε * collisionForm V p + U V) :
    integratedFluxDefect F P (smallFlux f R) (smallMeanFlux f R) ≤
      ε * dissipation F P + parallelDefect f R F +
        (∫ V, U V * F V) / N := by
  let A (i : Fin N) (V : Configuration N) := ⟪P V i, smallFluxTest f R V i⟫_ℝ * F V
  let B (i : Fin N) (V : Configuration N) := ⟪P V i, parallelFlux f R V i⟫_ℝ * F V
  let Q (V : Configuration N) := U V * F V
  have hibp := hp.parallel hN hF hs h.diff.continuous hJ hc hm hgood
  have hA (i : Fin N) : Integrable (A i) := hp.integrable_small_test_on_energy hs h hi hJ.continuous i
  have hB (i : Fin N) : Integrable (B i) := (hibp i).2.1
  have hQ : Integrable Q := hiU
  have h₁ := integrable_finset_sum univ fun i _ => hA i
  have h₂ := integrable_finset_sum univ fun i _ => hB i
  have h₃ := (hd.const_mul ε).add (hQ.div_const (N : ℝ))
  have he : (∫ V, -((∑ i, A i V) - ∑ i, B i V) / N) ≤
      ∫ V, ε * dissipationDensity F P V + Q V / N := by
    refine integral_mono_ae ((h₁.sub h₂).neg.div_const _) h₃ ?_
    filter_upwards [hn, hgood] with V hv hV
    by_cases hz : F V = 0
    · simp [A, B, Q, dissipationDensity, hz]
    have ht := hsharp V (hs hz) (hm.good hN (hV hz)).1 (hm.good hN (hV hz)).2 (P V)
    simp only [projectedTest_apply, inner_sub_right, sum_sub_distrib] at ht
    change -((∑ i, A i V) - ∑ i, B i V) / N ≤ ε * dissipationDensity F P V + Q V / N
    simp only [A, B, Q, parallelFlux, ← sum_mul, ← sub_mul, dissipationDensity, ← mul_div_assoc,
      ← add_div, ← mul_assoc, ← add_mul, ← neg_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht hv) (Nat.cast_nonneg _)
  have hb : parallelDefect f R F = -(∑ i, ∫ V, B i V) / N := by
    unfold parallelDefect
    rw [← sum_neg_distrib]
    exact congrArg (fun x : ℝ => x / N) (sum_congr rfl fun i _ => (hibp i).2.2)
  rw [integral_div, integral_neg, integral_sub h₁ h₂, integral_finset_sum _ (fun i _ => hA i),
    integral_finset_sum _ (fun i _ => hB i), integral_add (hd.const_mul ε)
      (hQ.div_const (N : ℝ)), integral_const_mul,
    integral_div] at he
  rw [hb]
  change -(∑ i, ∫ V, A i V) / N ≤ ε * (∫ V, dissipationDensity F P V) +
    (-(∑ i, ∫ V, B i V) / N) + (∫ V, Q V) / N
  rw [neg_sub, sub_div] at he
  rw [neg_div, neg_div]
  linarith only [he]

end Sharp
end FengWangKac
