import FengWangKac.FluxTailPair
import FengWangKac.FluxRewrite

/-!
# Rewriting the large-velocity part of the score pairing

In Proposition 4.7 only the mean-field term is integrated by parts.
Antisymmetry rewrites the remaining term as a pair interaction in the
score difference, in the normalization of the entropy dissipation.
-/

noncomputable section

open MeasureTheory Real Finset
open scoped InnerProductSpace

namespace FengWangKac

variable {N : ℕ} {F : Configuration N → ℝ} {P : Configuration N → Configuration N}
  {f : Velocity → ℝ} {G H K R : ℝ}

def largeFluxTest (f : Velocity → ℝ) (R : ℝ) (V : Configuration N) : Configuration N :=
  defectTest V (largeFlux f R) (largeMeanFlux f R)

def largeVelocityDefect (F : Configuration N → ℝ) (P : Configuration N → Configuration N)
    (f : Velocity → ℝ) (R : ℝ) :=
  integratedFluxDefect F P (largeFlux f R) (largeMeanFlux f R)

def largeDefectDensity (F : Configuration N → ℝ) (P : Configuration N → Configuration N)
    (f : Velocity → ℝ) (R : ℝ) (V : Configuration N) :=
  (largePairTerm f R V (P V) - (∑ i, largeMeanDefect f R (V i)) / N) * F V

theorem largePairTerm_symm (f : Velocity → ℝ) (R : ℝ) (V p : Configuration N) (a : ℝ) :
    largePairTerm f R V p * a =
    -(∑ i, ∑ j, ⟪p i, largeFlux f R (V i) (V j)⟫_ℝ * a) / (N : ℝ) ^ 2 := by
  let d (i j : Fin N) := ⟪p i, largeFlux f R (V i) (V j)⟫_ℝ
  have he (i j : Fin N) :
      -⟪p i - p j, largeFlux f R (V i) (V j)⟫_ℝ = -(d i j + d j i) := by
    rw [inner_sub_left, show d j i = -⟪p j, largeFlux f R (V i) (V j)⟫_ℝ by
      unfold d
      rw [largeFlux_swap f R (V i) (V j), inner_neg_right]]
    rfl
  have hs : (∑ i, ∑ j, d j i) = ∑ i, ∑ j, d i j := sum_comm
  simp only [largePairTerm, he, sum_neg_distrib, sum_add_distrib, hs, ← sum_mul]
  change -((∑ i, ∑ j, d i j) + _) / _ * a = -((∑ i, ∑ j, d i j) * a) / _
  ring

namespace HasWeakRelativeScore

theorem integrable_large_pair (hp : HasWeakRelativeScore F f P)
    (hs : Function.support F ⊆ lowEnergy K N) (h : FluxBounds f G H)
    (R : ℝ) (i j : Fin N) :
    Integrable (fun V => ⟪P V i, largeFlux f R (V i) (V j)⟫_ℝ * F V) := by
  let B (V : Configuration N) := ⟪P V i, collisionFlux f (V i) (V j)⟫_ℝ * F V
  have hb : Function.support B ⊆ lowEnergy K N := by
    intro V hv
    apply hs
    intro hz
    exact hv (by simp [B, hz])
  simp only [largeFlux, real_inner_smul_right, mul_assoc]
  exact integrable_mul_lowEnergy (hp.integrable_collision hs h i j) hb
    (continuous_const.sub (((fluxCutoff_smooth R).continuous.comp (continuous_apply i)).mul
      ((fluxCutoff_smooth R).continuous.comp (continuous_apply j))))

theorem large_mean (hp : HasWeakRelativeScore F f P) (hF : Integrable F)
    (hs : Function.support F ⊆ lowEnergy K N) (hg : Continuous (logGradient f))
    (hJ : ContDiff ℝ 1 (largeMeanFlux f R)) (i : Fin N) :
    Integrable (fun V => largeMeanDefect f R (V i) * F V) ∧
    Integrable (fun V => ⟪P V i, largeMeanFlux f R (V i)⟫_ℝ * F V) ∧
    (∫ V, largeMeanDefect f R (V i) * F V) =
      -(∫ V, ⟪P V i, largeMeanFlux f R (V i)⟫_ℝ * F V) := by
  let X := fun V : Configuration N => largeMeanFlux f R (V i)
  have hX : ContDiff ℝ 1 X := hJ.comp (contDiff_apply ℝ Velocity i)
  have he (V : Configuration N) : largeMeanDefect f R (V i) =
      particleDivergence X i V + ⟪X V, logGradient f (V i)⟫_ℝ := by
    simp only [largeMeanDefect, velocityDivergence, particleDivergence, particleGradient, X,
      Function.update_self]
  simp_rw [he]
  obtain ⟨C,hC⟩ := (lowEnergy_isCompact K N).exists_bound_of_continuousOn hX.continuous.continuousOn
  exact ⟨integrable_mul_lowEnergy hF hs ((continuous_particleDivergence hX i).add
    (hX.continuous.inner (hg.comp (continuous_apply i)))),
    hp.integrable_pairing hs i hX.continuous.aestronglyMeasurable hC, hp.test hs i hX⟩

theorem largeVelocityDefect_eq (hp : HasWeakRelativeScore F f P) (hF : Integrable F)
    (hs : Function.support F ⊆ lowEnergy K N) (h : FluxBounds f G H)
    (hJ : ContDiff ℝ 1 (largeMeanFlux f R)) :
    Integrable (largeDefectDensity F P f R) ∧
      largeVelocityDefect F P f R = ∫ V, largeDefectDensity F P f R V := by
  let A (i j : Fin N) (V : Configuration N) := ⟪P V i, largeFlux f R (V i) (V j)⟫_ℝ * F V
  let B (i : Fin N) (V : Configuration N) := ⟪P V i, largeMeanFlux f R (V i)⟫_ℝ * F V
  let D (i : Fin N) (V : Configuration N) := largeMeanDefect f R (V i) * F V
  have hm := hp.large_mean hF hs h.diff.continuous hJ
  have hD (i : Fin N) : Integrable (D i) := (hm i).1
  have hB (i : Fin N) : Integrable (B i) := (hm i).2.1
  have hA (i j : Fin N) : Integrable (A i j) := hp.integrable_large_pair hs h R i j
  have hsum (i : Fin N) : Integrable (fun V => ∑ j, A i j V) :=
    integrable_finset_sum _ fun j _ => hA i j
  have h₀ : Integrable (fun V => -(∑ i, ∑ j, A i j V) / (N : ℝ) ^ 2) :=
    (integrable_finset_sum univ (fun i _ => hsum i)).neg.div_const ((N : ℝ) ^ 2)
  have h₁ := (integrable_finset_sum univ (fun i _ => hD i)).div_const (N : ℝ)
  have heq : largeDefectDensity F P f R = fun V =>
      -(∑ i, ∑ j, A i j V) / (N : ℝ) ^ 2 - (∑ i, D i V) / N := by
    funext V
    rw [largeDefectDensity, sub_mul, largePairTerm_symm, div_mul_eq_mul_div, sum_mul]
  rw [heq]
  refine ⟨h₀.sub h₁, ?_⟩
  have hmean : (∫ V, ∑ i, D i V) = -(∑ i, ∫ V, B i V) := by
    rw [integral_finset_sum _ (fun i _ => hD i), ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => (hm i).2.2
  have he (i : Fin N) :
      (∫ V, ⟪P V i, fluxDifference (largeFlux f R) (largeMeanFlux f R) V i⟫_ℝ * F V) =
      (∫ V, ∑ j, A i j V) / N - ∫ V, B i V := by
    simp_rw [fluxDifference_pairing]
    rw [integral_sub ((hsum i).div_const _) (hB i), integral_div]
  unfold largeVelocityDefect integratedFluxDefect
  simp_rw [he]
  rw [sum_sub_distrib, ← sum_div, integral_sub h₀ h₁, integral_div, integral_neg,
    integral_div, integral_finset_sum _ (fun i _ => hsum i), hmean]
  ring

/-- Definition 4.3 applied to the original integrated defect of Lemma 4.2. -/
theorem integratedDefect_split (hp : HasWeakRelativeScore F f P) (hF : Integrable F)
    (hs : Function.support F ⊆ lowEnergy K N) (h : FluxBounds f G H)
    {A a : ℝ} (hw : FluxWeight f A a) (hg : ContDiff ℝ 1 (logGradient f))
    (hJ : ContDiff ℝ 1 (meanFlux f)) (hJR : ContDiff ℝ 1 (largeMeanFlux f R))
    (hi : ∀ i j : Fin N, i ≠ j → Integrable (fun V => directedDefect f (V i) (V j) * F V)) :
    integratedDefect f F =
      integratedFluxDefect F P (smallFlux f R) (smallMeanFlux f R) + largeVelocityDefect F P f R := by
  rw [hp.integratedDefect_eq hF hs hg h hJ hi]
  unfold largeVelocityDefect integratedFluxDefect
  rw [← add_div, ← neg_add, ← sum_add_distrib]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  let A := fun V => ⟪P V i, fluxDifference (collisionFlux f) (meanFlux f) V i⟫_ℝ * F V
  let B := fun V => ⟪P V i, fluxDifference (largeFlux f R) (largeMeanFlux f R) V i⟫_ℝ * F V
  have ha : Integrable A := by
    unfold A
    simp_rw [fluxDifference_pairing]
    exact ((integrable_finset_sum _ fun j _ => hp.integrable_collision hs h i j).div_const _).sub
      (hp.mean hF hs hg.continuous hJ i).2.1
  have hb : Integrable B := by
    unfold B
    simp_rw [fluxDifference_pairing]
    exact ((integrable_finset_sum _ fun j _ => hp.integrable_large_pair hs h R i j).div_const _).sub
      (hp.large_mean hF hs hg.continuous hJR i).2.1
  have hs' : (fun V => ⟪P V i, fluxDifference (smallFlux f R) (smallMeanFlux f R) V i⟫_ℝ *
      F V) = fun V => A V - B V := by
    funext V
    simp only [A, B, fluxDifference_pairing, collisionFlux_split f R, h.meanFlux_split hw R,
      Pi.add_apply, inner_add_right, add_mul, sum_add_distrib, add_div]
    ring
  rw [hs', integral_sub ha hb, sub_add_cancel]

end HasWeakRelativeScore

end FengWangKac
