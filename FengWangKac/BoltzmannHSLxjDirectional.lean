import FengWangKac.BoltzmannHSLxjDrift

/-! # Pointwise transport of the regularized value -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}

variable {a : ℝ → H} {A : Coordinates H E}

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {m : Measure E} [m.IsAddHaarMeasure]

variable (q : Localizer m r) [Nonempty H] (P : Game A)

theorem Game.direction (hs : s ∈ Icc 0 P.T) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc s P.T, t - s ≤ δ → ∀ h,
      q.avg (P.value t) (A.obs h) ≤ q.avg (P.value s) (A.obs h) +
        (t-s)*(P.M*r + ε + (P.η+ε)*A.cost h -
          fderiv ℝ (q.avg (P.value s)) (A.obs h) (A.drift h)) := by
  obtain ⟨δ,hδ,hu⟩ := drift_remainder A (q.avg_sm (P.value_cont hs)) P.lip_nonneg
    (P.avg_lip q hs) (half_pos hε)
  obtain ⟨d,hd,hv⟩ := A.short_drift (mul_nonneg P.fidelity (show 0 ≤ (2:ℝ) by norm_num))
    (half_pos hε)
  refine ⟨min δ d,lt_min hδ hd,fun t ht hm h => ?_⟩
  have hts := sub_nonneg.mpr ht.1
  have hl := P.avg_shift q h hs ht (A.obs h)
  rw [sub_self,norm_zero] at hl
  have hp := hu (t-s) ⟨hts,(le_min_iff.mp hm).1⟩ h
  have hq := hv (t-s) ⟨hts,(le_min_iff.mp hm).2⟩ h
  linarith [mul_le_mul_of_nonneg_left hq hts]

end Transport
end FengWangKac.Boltzmann
