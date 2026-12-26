import FengWangKac.KacMollifiedFluxLocal
import FengWangKac.KacMollifiedFluxDivergence

/-!
# Testing the mollified generator by the local pair flux

The weak score identity first identifies the mollified generator with
a sum of classical divergences on the region of interest. A second
integration by parts transfers these derivatives to the smooth spatial
test. The larger compact set keeps the entire translated kernel away
from velocity coincidences.
-/

noncomputable section
open MeasureTheory Finset
open scoped ContDiff InnerProductSpace

namespace FengWangKac

variable {N n : ℕ} {F φ : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {K L : Set (Configuration N)} {V : Configuration N}

namespace KacMollifiedFlux

private theorem integral_pairs (p : Fin N → Fin N → Configuration N → ℝ)
    (hi : ∀ i j, i ≠ j → Integrable (p i j)) :
    (∫ W, (∑ i, ∑ j ∈ Ioi i, p i j W) / N) =
      (∑ i, ∑ j ∈ Ioi i, ∫ W, p i j W) / N := by
  have hp (i : Fin N) : Integrable (fun W => ∑ j ∈ Ioi i, p i j W) :=
    integrable_finset_sum _ fun j hj => hi i j (mem_Ioi.mp hj).ne
  rw [integral_div, integral_finset_sum _ (fun i _ => hp i)]
  refine congrArg (fun x : ℝ => x / N) (sum_congr rfl fun i _ => ?_)
  exact integral_finset_sum _ fun j hj => hi i j (mem_Ioi.mp hj).ne

private theorem pair_divergence_ibp (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    {B : Configuration N → Velocity} (hb : ContDiff ℝ ∞ B) (i j : Fin N) :
    Integrable (fun V => φ V * (particleDivergence B i V - particleDivergence B j V)) ∧
    (∫ V, φ V * (particleDivergence B i V - particleDivergence B j V)) =
      -(∫ V, ⟪particleGradient φ i V - particleGradient φ j V, B V⟫_ℝ) := by
  obtain ⟨hi,hg,he⟩ := divergence_ibp hφ hk hb i
  obtain ⟨hj,hh,hf⟩ := divergence_ibp hφ hk hb j
  simp_rw [mul_sub, inner_sub_left]
  refine ⟨hi.sub' hj, ?_⟩
  rw [integral_sub hi hj, integral_sub hg hh, he, hf]
  ring

end KacMollifiedFlux

open KacMollifiedFlux

/-- The regularized rate is a classical divergence on the interior region. -/
theorem HasWeakScore.particleMollifiedRate_eq (ha : HasWeakScore F A) (hi : Integrable F)
    (hL : IsCompact L) (hd : ∀ W ∈ L, Function.Injective W)
    (hb : ∀ W, ‖V - W‖ ≤ 1 / ((n : ℝ) + 1) → W ∈ L) :
    particleMollifiedRate n F V =
      (∑ i, ∑ j ∈ Ioi i,
        (particleDivergence (particleMollify n (localPairFlux L F A i j)) i V -
          particleDivergence (particleMollify n (localPairFlux L F A i j)) j V)) / N := by
  let ψ := particleBumpTest n V
  have hs : tsupport ψ ⊆ L := fun W hW => hb W (particleBumpTest_tsupport hW)
  have he (i j : Fin N) (hij : i ≠ j) :=
    pair_ibp ha hi hL hd (particleBumpTest_smooth n V) hs hij
  let p := fun (i j : Fin N) (W : Configuration N) =>
    (particleDivergence (kacPairFlux ψ i j) i W -
      particleDivergence (kacPairFlux ψ i j) j W) * F W
  have hr : particleMollifiedRate n F V = (∫ W, (∑ i, ∑ j ∈ Ioi i, p i j W) / N) := by
    simp only [particleMollifiedRate, kacGenerator, div_mul_eq_mul_div, sum_mul, p, ψ]
  rw [hr, integral_pairs p (fun i j hij => (he i j hij).1)]
  refine congrArg (fun x : ℝ => x / N) (sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_)
  have hij := (mem_Ioi.mp hj).ne
  have hg := ha.integrable_localPairFlux hL hd hij
  rw [particleDivergence_mollify hg, particleDivergence_mollify hg]
  exact (he i j hij).2

/-- Integration by parts for the mollified master equation against any
smooth test supported on the smaller compact set. The buffer condition
already ensures that the smaller set avoids collisions. -/
theorem HasWeakScore.integral_particleMollifiedRate (ha : HasWeakScore F A) (hi : Integrable F)
    (hK : IsCompact K) (hL : IsCompact L) (hd : ∀ W ∈ L, Function.Injective W)
    (hb : ∀ V ∈ K, ∀ W, ‖V - W‖ ≤ 1 / ((n : ℝ) + 1) → W ∈ L)
    (hφ : ContDiff ℝ ∞ φ) (hs : Function.support φ ⊆ K) :
    (∫ V, φ V * particleMollifiedRate n F V) =
      -(∑ i, ∑ j ∈ Ioi i, ∫ V, ⟪particleGradient φ i V - particleGradient φ j V,
        particleMollify n (localPairFlux L F A i j) V⟫_ℝ) / N := by
  let B := fun i j => particleMollify n (localPairFlux L F A i j)
  let p := fun (i j : Fin N) (V : Configuration N) =>
    φ V * (particleDivergence (B i j) i V - particleDivergence (B i j) j V)
  have hk := HasCompactSupport.of_support_subset_isCompact hK hs
  have he (i j : Fin N) (hij : i ≠ j) := pair_divergence_ibp hφ hk
    (particleMollify_smooth (ha.integrable_localPairFlux hL hd hij).locallyIntegrable n) i j
  have hr (V : Configuration N) :
      φ V * particleMollifiedRate n F V = (∑ i, ∑ j ∈ Ioi i, p i j V) / N := by
    by_cases h : φ V = 0
    · simp [p,h]
    rw [ha.particleMollifiedRate_eq hi hL hd (hb V (hs h)), ← mul_div_assoc]
    simp only [mul_sum, p, B]
  simp_rw [hr]
  rw [integral_pairs p (fun i j hij => (he i j hij).1), ← sum_neg_distrib]
  refine congrArg (fun x : ℝ => x / N) (sum_congr rfl fun i _ => ?_)
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun j hj => (he i j (mem_Ioi.mp hj).ne).2

end FengWangKac
