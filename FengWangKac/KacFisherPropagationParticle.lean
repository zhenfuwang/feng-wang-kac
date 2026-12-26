import FengWangKac.KacFisherPropagationGenerator
import FengWangKac.KacFisherPropagationTotal

/-!
# A Fisher-contractive implicit collision on N-particle densities

The input is a positive polynomial, even under the exchange of the
selected pair. A single smooth output satisfies all weak equations
and comparisons with compact energy weights. Pointwise bounds need be
imposed only on the shell where the output is being estimated.
-/

noncomputable section
open MeasureTheory Real
open scoped ContDiff

namespace FengWangKac.KacFisherPropagation
open Rotation

variable {N : ℕ} {i j : Fin N} {s h : ℝ} {F G W φ : Configuration N → ℝ}

theorem PairStep.test (hstep : PairStep i j s h F G) (hij : i ≠ j) (hs : 0 < s)
    (hw : InvariantWeight i j W) (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G)
    (hφ : ContDiff ℝ ∞ φ) :
    average W (fun V => φ V * G V) =
      average W (fun V => φ V * F V) + h * average W (fun V => pairOperator i j s φ V * G V) := by
  let P := pairOperator i j s φ
  have hP : Continuous P := (pairOperator_smooth hs hφ i j).continuous
  let A := fun V => φ V * F V
  let B := fun V => P V * G V
  have hA : Continuous A := hφ.continuous.mul hf.continuous
  have hB : Continuous B := hP.mul hg.continuous
  have he : average W (fun V => A V + h * B V) = average W A + h * average W B := by
    unfold average
    rw [← integral_const_mul,← integral_add (hw.integrable hA) ((hw.integrable hB).const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun V => by ring)
  refine Eq.trans ?_ he
  refine hw.ext hij (hφ.continuous.mul hg.continuous)
    (hA.add (continuous_const.mul hB)) fun V => ?_
  let R := slice i j W V
  have hr : Weight R := hw.radial V
  let p := slice i j φ V
  let g := slice i j G V
  let T := fun r => rate s r * lap p r * g r
  have hT : Continuous T := (((rate_smooth hs).mul (lap_smooth (slice_regular hφ i j V))).mul
    (slice_regular hg i j V)).continuous
  have ha : Continuous (slice i j A V) :=
    hA.comp ((replacePair_smooth i j).continuous.comp (continuous_const.prodMk continuous_id))
  have hu := weak_equation hr hs (slice_regular hg i j V) (h/2) (slice_regular hφ i j V)
  rw [hstep V] at hu
  refine hu.trans ?_
  change avg R (slice i j A V) + h / 2 * avg R T =
    avg R (slice i j (fun z => A z + h * B z) V)
  unfold avg
  rw [← integral_const_mul,← integral_add (hr.int_mul ha) ((hr.int_mul hT).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  dsimp only [T,p,g,A,B,P,slice]
  rw [pairOperator_slice hij hφ]
  unfold slice
  ring

/-- A single regularized collision acts on the full configuration
space and is tested in the original particle coordinates. -/
theorem particle_pair_step (hij : i ≠ j) (hs : 0 < s) (hh : 0 ≤ h)
    (hf : F ∈ configurationAlgebra N) (hp : ∀ V, 0 < F V)
    (he : ∀ V, F (V ∘ Equiv.swap i j) = F V) :
    ∃ G : Configuration N → ℝ, ContDiff ℝ ∞ G ∧ (∀ V, 0 < G V) ∧ PairStep i j s h F G ∧
      (∀ (V : Configuration N) (a b : ℝ), (∀ W, energy W = energy V → a ≤ F W ∧ F W ≤ b) →
        a ≤ G V ∧ G V ≤ b) ∧
      ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ y, 0 ≤ y → 0 ≤ ψ y) →
        let W := ψ ∘ energy (N := N)
        average W G = average W F ∧ average W (totalCost G) ≤ average W (totalCost F) ∧
        ∀ φ, ContDiff ℝ ∞ φ → average W (fun V => φ V * G V) =
          average W (fun V => φ V * F V) +
            h * average W (fun V => pairOperator i j s φ V * G V) := by
  obtain ⟨G,hg,hq,hstep⟩ := exists_pair_step hij hs hh hf hp he
  have hc := configuration_smooth hf
  refine ⟨G,hg,hq,hstep,fun V _ _ => hstep.shell_bounds hij hs hh hg V,fun ψ hd hk hn => ?_⟩
  have hw := energy_weight hij hd hk hn
  exact ⟨hstep.mass hij hs hw hc hg,hstep.total_contraction hij hs hh hw hc hp hg hq he,
    fun _ hφ => hstep.test hij hs hw hc hg hφ⟩

end FengWangKac.KacFisherPropagation
