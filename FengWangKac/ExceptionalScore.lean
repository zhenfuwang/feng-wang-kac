import FengWangKac.ExceptionalPair
import FengWangKac.FluxRewriteMean
import FengWangKac.FluxSmall

/-!
# The small-velocity defect on an energy branch

Integrating the mean term by parts in the weak score identity requires
only its continuous differentiability. The singular pair term is left in
score form and is integrable by the flux bound on the energy sublevel.
-/

noncomputable section

open MeasureTheory Real Finset
open scoped InnerProductSpace

namespace FengWangKac

variable {N : ℕ} {F : Configuration N → ℝ} {P : Configuration N → Configuration N}
  {f : Velocity → ℝ} {G H K R : ℝ}

/-- The integrand from the first identity in the proof of Lemma 5.6. -/
def smallDefectDensity (F : Configuration N → ℝ) (P : Configuration N → Configuration N)
    (f : Velocity → ℝ) (R : ℝ) (V : Configuration N) :=
  (smallPairTerm f R V (P V) - (∑ i, smallMeanDefect f R (V i)) / N) * F V

namespace HasWeakRelativeScore

theorem integrable_small_pair (hp : HasWeakRelativeScore F f P)
    (hs : Function.support F ⊆ lowEnergy K N) (h : FluxBounds f G H)
    (R : ℝ) (i j : Fin N) :
    Integrable (fun V => ⟪P V i, smallFlux f R (V i) (V j)⟫_ℝ * F V) := by
  let B (V : Configuration N) := ⟪P V i, collisionFlux f (V i) (V j)⟫_ℝ * F V
  have hb : Function.support B ⊆ lowEnergy K N := by
    intro V hv
    apply hs
    intro hz
    exact hv (by simp [B, hz])
  simp only [smallFlux, real_inner_smul_right, mul_assoc (_ * _)]
  have hc := (fluxCutoff_smooth R).continuous
  exact integrable_mul_lowEnergy (hp.integrable_collision hs h i j) hb
    ((hc.comp (continuous_apply i)).mul (hc.comp (continuous_apply j)))

theorem small_mean (hp : HasWeakRelativeScore F f P) (hF : Integrable F)
    (hs : Function.support F ⊆ lowEnergy K N) (hg : Continuous (logGradient f))
    (hJ : ContDiff ℝ 1 (smallMeanFlux f R)) (i : Fin N) :
    Integrable (fun V => smallMeanDefect f R (V i) * F V) ∧
    Integrable (fun V => ⟪P V i, smallMeanFlux f R (V i)⟫_ℝ * F V) ∧
    (∫ V, smallMeanDefect f R (V i) * F V) =
      -(∫ V, ⟪P V i, smallMeanFlux f R (V i)⟫_ℝ * F V) := by
  let X := fun V : Configuration N => smallMeanFlux f R (V i)
  have hX : ContDiff ℝ 1 X := hJ.comp (contDiff_apply ℝ Velocity i)
  have he (V : Configuration N) : smallMeanDefect f R (V i) =
      particleDivergence X i V + ⟪X V, logGradient f (V i)⟫_ℝ := by
    simp only [smallMeanDefect, velocityDivergence, particleDivergence, particleGradient, X,
      Function.update_self]
  simp_rw [he]
  obtain ⟨C,hC⟩ := (lowEnergy_isCompact K N).exists_bound_of_continuousOn hX.continuous.continuousOn
  exact ⟨integrable_mul_lowEnergy hF hs ((continuous_particleDivergence hX i).add
    (hX.continuous.inner (hg.comp (continuous_apply i)))),
    hp.integrable_pairing hs i hX.continuous.aestronglyMeasurable hC, hp.test hs i hX⟩

theorem integrable_small_test (hp : HasWeakRelativeScore F f P) (hF : Integrable F)
    (hs : Function.support F ⊆ lowEnergy K N) (h : FluxBounds f G H)
    (hJ : ContDiff ℝ 1 (smallMeanFlux f R)) (i : Fin N) :
    Integrable (fun V => ⟪P V i, smallFluxTest f R V i⟫_ℝ * F V) := by
  change Integrable (fun V =>
    ⟪P V i, fluxDifference (smallFlux f R) (smallMeanFlux f R) V i⟫_ℝ * F V)
  simp_rw [fluxDifference_pairing]
  exact ((integrable_finset_sum _ fun j _ => hp.integrable_small_pair hs h R i j).div_const _).sub
    (hp.small_mean hF hs h.diff.continuous hJ i).2.1

theorem smallDefect_eq (hp : HasWeakRelativeScore F f P) (hF : Integrable F)
    (hs : Function.support F ⊆ lowEnergy K N) (h : FluxBounds f G H)
    (hJ : ContDiff ℝ 1 (smallMeanFlux f R)) :
    Integrable (smallDefectDensity F P f R) ∧
    integratedFluxDefect F P (smallFlux f R) (smallMeanFlux f R) =
      ∫ V, smallDefectDensity F P f R V := by
  let A (i : Fin N) (V : Configuration N) :=
    ∑ j, ⟪P V i, smallFlux f R (V i) (V j)⟫_ℝ * F V
  let B (i : Fin N) (V : Configuration N) := ⟪P V i, smallMeanFlux f R (V i)⟫_ℝ * F V
  let D (i : Fin N) (V : Configuration N) := smallMeanDefect f R (V i) * F V
  have hm := hp.small_mean hF hs h.diff.continuous hJ
  have hD (i : Fin N) : Integrable (D i) := (hm i).1
  have hB (i : Fin N) : Integrable (B i) := (hm i).2.1
  have hA (i : Fin N) : Integrable (A i) :=
    integrable_finset_sum _ fun j _ => hp.integrable_small_pair hs h R i j
  have h₀ : Integrable (fun V => -(∑ i, A i V) / (N : ℝ) ^ 2) :=
    (integrable_finset_sum univ (fun i _ => hA i)).neg.div_const _
  have h₁ := (integrable_finset_sum univ (fun i _ => hD i)).div_const (N : ℝ)
  have heq : smallDefectDensity F P f R = fun V =>
      -(∑ i, A i V) / (N : ℝ) ^ 2 - (∑ i, D i V) / N := by
    funext V
    simp only [smallDefectDensity, smallPairTerm_symm, sub_mul, div_mul_eq_mul_div, neg_mul,
      sum_mul, A, D]
  rw [heq]
  refine ⟨h₀.sub h₁, ?_⟩
  have hmean : (∫ V, ∑ i, D i V) = -(∑ i, ∫ V, B i V) := by
    rw [integral_finset_sum _ (fun i _ => hD i), ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => (hm i).2.2
  have he (i : Fin N) :
      (∫ V, ⟪P V i, fluxDifference (smallFlux f R) (smallMeanFlux f R) V i⟫_ℝ * F V) =
      (∫ V, A i V) / N - ∫ V, B i V := by
    simp_rw [fluxDifference_pairing]
    rw [integral_sub ((hA i).div_const _) (hB i), integral_div]
  unfold integratedFluxDefect
  simp_rw [he]
  rw [sum_sub_distrib, ← sum_div, integral_sub h₀ h₁, integral_div, integral_neg,
    integral_div, integral_finset_sum _ (fun i _ => hA i), hmean]
  ring

end HasWeakRelativeScore

end FengWangKac
