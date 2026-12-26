import FengWangKac.ShortPairGenerator
import FengWangKac.ShortTailMarginalMoment
import FengWangKac.ParticleCalculus

/-!
# Integrating the singular pair weight

For a density dominated by the high-energy Gaussian product, each
two-particle inverse-square moment carries an exponential factor. Summation
over pairs loses at most N². Spatial measurability of a smooth test's
generator follows from differentiability off the diagonals.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff

namespace FengWangKac.ShortPair

variable {N : ℕ} {L : ℝ} {φ : Configuration N → ℝ}

private theorem measurable_divergence (hφ : ContDiff ℝ ∞ φ)
    {i j : Fin N} (hij : i ≠ j) (k : Fin N) :
    AEStronglyMeasurable (particleDivergence (kacPairFlux φ i j) k) volume := by
  unfold particleDivergence
  refine Finset.aestronglyMeasurable_fun_sum _ ?_
  intro m _
  let g := fun V : Configuration N => kacPairFlux φ i j V m
  let x := injectionAt k (EuclideanSpace.single m 1)
  have hc : Continuous (fun d : Configuration N →L[ℝ] ℝ => d x) :=
    continuous_id.clm_apply continuous_const
  refine (hc.measurable.comp (measurable_fderiv ℝ g)).aestronglyMeasurable.congr ?_
  filter_upwards [ae_velocities_ne hij] with V hV
  have hd := differentiableAt_kacPairFlux hφ hV
  have hg : DifferentiableAt ℝ g V :=
    (EuclideanSpace.proj (𝕜 := ℝ) m).differentiableAt.comp V hd
  exact (particleGradient_apply hg k m).symm

theorem measurable_generator (hφ : ContDiff ℝ ∞ φ) :
    AEStronglyMeasurable (kacGenerator φ) volume := by
  unfold kacGenerator
  suffices h : AEStronglyMeasurable (fun V => ∑ i, ∑ j ∈ Ioi i, pairGenerator φ V i j) volume from
    (h.aemeasurable.div_const (N : ℝ)).aestronglyMeasurable
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun j hj => ?_
  have hd := measurable_divergence hφ (mem_Ioi.mp hj).ne
  exact (hd i).sub (hd j)

theorem totalWeight_moment (hL : 0 < L) :
    ∃ B > (0:ℝ), ∀ {N : ℕ} {D : Configuration N → ℝ},
      ShortTail.Dominated L D → Integrable D →
      Integrable (fun V => totalWeight V * D V) ∧
      (∫ V, totalWeight V * D V) ≤ B * (N : ℝ) ^ 2 * exp (-2 * (N:ℝ)) := by
  obtain ⟨B,hB,h⟩ := ShortTail.singular_moment hL
  refine ⟨B,hB,?_⟩
  intro n D hD hi
  have hp (i j : Fin n) (hj : j ∈ Ioi i) :
      Integrable (fun V => pairWeight (V i) (V j) * D V) :=
    (h hD hi i j (mem_Ioi.mp hj).ne).1
  have hs (i : Fin n) := integrable_finset_sum _ (hp i)
  simp only [totalWeight,sum_mul]
  refine ⟨integrable_finset_sum _ (fun i _ => hs i),?_⟩
  rw [integral_finset_sum _ (fun i _ => hs i)]
  simp_rw [fun i => integral_finset_sum _ (hp i)]
  have hl (i : Fin n) : (∑ j ∈ Ioi i, ∫ V, pairWeight (V i) (V j) * D V) ≤
      ∑ _j : Fin n, B * exp (-2 * (n:ℝ)) := by
    refine (sum_le_sum (s := Ioi i) (fun j hj => (h hD hi i j (mem_Ioi.mp hj).ne).2)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
  refine (sum_le_sum (s := univ) (fun i _ => hl i)).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end FengWangKac.ShortPair
