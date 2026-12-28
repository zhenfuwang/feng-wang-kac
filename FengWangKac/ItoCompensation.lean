import FengWangKac.ItoDamping

/-! # Eliminating a local drift from the complex exponential balance -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}
variable {d e : ℝ × Ω → ℝ} {X M : ℝ → Ω → ℝ}

theorem Balance.compensate [IsFiniteMeasure Q]
    (h : Balance Q ℱ (wave X) (waveGenerator X d e)) (hp : Paths Q (wave X))
    (hd : Rate Q ℱ d) :
    Balance Q ℱ (wave (fun t x => X t x - driftIntegral d t x))
      (damping (fun t x => X t x - driftIntegral d t x) e) := by
  have hf := h.factor hp hd.neg.primitive
  have he : wave (fun t x => X t x - driftIntegral d t x) =
      (fun t x => wave (driftIntegral (fun w => -d w)) t x * wave X t x) := by
    funext t x
    simp only [wave,drift_neg,← phase_add,sub_eq_add_neg,add_comm]
  rw [he]
  refine hf.congr_rate (fun T _ => ae_of_all _ fun w => ?_)
  simp only [waveGenerator,damping,waveDrift,wave,drift_neg,Complex.ofReal_neg,
    sub_eq_add_neg,phase_add]
  ring

def compensated (X : ℝ → Ω → ℝ) (d : ℝ × Ω → ℝ) (t : ℝ) (x : Ω) :=
  X t x - X 0 x - driftIntegral d t x

omit mΩ in
theorem compensated_zero (X : ℝ → Ω → ℝ) (d : ℝ × Ω → ℝ) (x : Ω) :
    compensated X d 0 x = 0 := by rw [compensated,drift_zero,sub_self,sub_zero]

end FengWangKac.Ito
