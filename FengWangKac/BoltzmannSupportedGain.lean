import FengWangKac.BoltzmannGaussianOperator
import FengWangKac.BoltzmannSector

/-! # Automatic finiteness of the mixed gain on bounded energy sets -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {W : Rate} {hf : PositiveDensity f} {a A c C s L : ℝ}
variable {i l : Fin n}
open scoped ENNReal
variable {R T t : ℝ} {u : ℝ → Velocity → ℝ} {S : Set (Configuration n)}

theorem TwoGaussians.projection_integrable (h : TwoGaussians f c C a A)
    (hf : PositiveDensity f) (hF : Integrable F) (hb : W.pair.Bounded L)
    (hs : ∀ᵐ V ∂volume, F V ≠ 0 → ‖V i‖ ≤ R) :
    Integrable (fun V => F V * projection W f (V i)) := by
  have hp := projection_meas hb hf
  have hm : AEMeasurable (fun V : Configuration n => projection W f (V i)) volume := by
    refine ⟨_,hp.measurable_mk.comp (measurable_pi_apply i),?_⟩
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => (volume : Measure Velocity))
      (i := i)).eventually hp.ae_eq_mk
  refine (hF.norm.mul_const (collisionBound C a L / gaussianFloor c A R)).mono'
    (hF.aemeasurable.mul hm).aestronglyMeasurable ?_
  filter_upwards [hs] with V hv
  by_cases hz : F V = 0
  · simp [hz]
  rw [norm_mul,Real.norm_eq_abs (projection _ _ _)]
  exact mul_le_mul_of_nonneg_left (h.local_projection hf hb (hv hz)) (norm_nonneg _)

theorem finiteGain_of_support (he : ExchangeableDensity F)
    (hF : EntropyPair F (tensorDensity f)) (hf : PositiveDensity f)
    (h : TwoGaussians f c C a A) (hn : 2 ≤ n) (hb : W.pair.Bounded L)
    (hs : ∀ᵐ V ∂volume, F V ≠ 0 → ‖V i‖ ≤ R) : FiniteGain W F hf :=
  (finiteGain_iff he hF hf hn hb i).mpr (h.projection_integrable hf hF.integrable_left hb hs)

theorem finiteGain_of_energy (he : ExchangeableDensity F)
    (hF : EntropyPair F (tensorDensity f)) (hf : PositiveDensity f)
    (h : TwoGaussians f c C a A) (hn : 2 ≤ n) (hb : W.pair.Bounded L)
    (hs : ∀ᵐ V ∂volume, F V ≠ 0 → V ∈ lowEnergy R n) : FiniteGain W F hf := by
  let i : Fin n := ⟨0,by omega⟩
  exact finiteGain_of_support he hF hf h hn hb
    (hs.mono fun V hv hV => (lowEnergy_sector R n).bounded V (hv hV) i)

end FengWangKac.Boltzmann
