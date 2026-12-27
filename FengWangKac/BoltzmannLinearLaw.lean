import FengWangKac.BoltzmannEntropyLinear

/-! # Nonnegative rate combinations including infinite dissipation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j k : Fin n} {U V W : Rate} {c d L M : ℝ}
variable {f : Velocity → ℝ} {F G : Configuration n → ℝ}

open scoped ENNReal
namespace Combination

theorem particle_law (h : Combination W U V c d) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hij : i ≠ j) :
    (W.particle hij).law = ENNReal.ofReal c • (U.particle hij).law +
      ENNReal.ofReal d • (V.particle hij).law := by
  let g := fun A : Rate => fun x => ENNReal.ofReal ((A.particle hij).rate x)
  have hm (A : Rate) : Measurable (g A) := (A.particle hij).measurable.ennreal_ofReal
  have he : g W = ENNReal.ofReal c • g U + ENNReal.ofReal d • g V := by
    ext x
    change ENNReal.ofReal (W (event i j x)) =
      ENNReal.ofReal c * ENNReal.ofReal (U (event i j x)) +
        ENNReal.ofReal d * ENNReal.ofReal (V (event i j x))
    rw [h,ENNReal.ofReal_add (mul_nonneg hc (U.nonneg _)) (mul_nonneg hd (V.nonneg _)),
      ENNReal.ofReal_mul hc,ENNReal.ofReal_mul hd]
  change (attempts n).withDensity (g W) = _
  rw [he,withDensity_add_left ((hm U).const_smul _) _,withDensity_smul _ (hm U),
    withDensity_smul _ (hm V)]
  rfl

theorem finite (h : Combination W U V c d) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hf : PositiveDensity f) (hu : PairIntegrable U f) (hv : PairIntegrable V f)
    (h₁ : FiniteProduction U F f k) (h₂ : FiniteProduction V F f k) :
    FiniteProduction W F f k := by
  refine ⟨fun i j hij => ?_,((h₁.first.const_mul c).add (h₂.first.const_mul d)).congr
    ((h.first hf hu hv F k).mono fun _ he => he.symm)⟩
  have hU := h₁.pair i j hij
  have hV := h₂.pair i j hij
  constructor <;> rw [h.particle_law hc hd hij]
  · exact ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure hU.support _,
      Measure.ae_smul_measure hV.support _⟩
  · exact (hU.logarithm.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hV.logarithm.smul_measure ENNReal.ofReal_ne_top)
  · exact (hU.cost.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hV.cost.smul_measure ENNReal.ofReal_ne_top)
  exact (hU.excess.smul_measure ENNReal.ofReal_ne_top).add_measure
    (hV.excess.smul_measure ENNReal.ofReal_ne_top)

theorem cost (h : Combination W U V c d) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hij : i ≠ j) (F G : Configuration n → ℝ) :
    (W.particle hij).totalCost F G = ENNReal.ofReal c * (U.particle hij).totalCost F G +
      ENNReal.ofReal d * (V.particle hij).totalCost F G := by
  rw [Jump.totalCost,h.particle_law hc hd hij,lintegral_add_measure,lintegral_smul_measure,
    lintegral_smul_measure]
  rfl

theorem extended (h : Combination W U V c d) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (F : Configuration n → ℝ) (f : Velocity → ℝ) :
    extendedDissipation W F f = ENNReal.ofReal c * extendedDissipation U F f +
      ENNReal.ofReal d * extendedDissipation V F f := by
  rw [extendedDissipation,extendedDissipation,extendedDissipation,
    mul_left_comm (ENNReal.ofReal c),mul_left_comm (ENNReal.ofReal d),← mul_add]
  congr 1
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · simp only [dif_pos hij,h.cost hc hd]
  simp [hij]

end Combination
end FengWangKac.Boltzmann
