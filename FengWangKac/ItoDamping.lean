import FengWangKac.ItoDriftPhase

/-! # Initial multipliers and the quadratic term of the phase generator -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}
variable {d e : ℝ × Ω → ℝ} {X M : ℝ → Ω → ℝ}

def damping (M : ℝ → Ω → ℝ) (e : ℝ × Ω → ℝ) (w : ℝ × Ω) : ℂ :=
  wave M w.1 w.2 * (-(e w : ℂ) / 2)

def waveGenerator (X : ℝ → Ω → ℝ) (d e : ℝ × Ω → ℝ) (w : ℝ × Ω) : ℂ :=
  waveDrift X d w + damping X e w

theorem Balance.initial_mul (h : Balance Q ℱ Z u) (hg : Weight ℱ 0 G) :
    Balance Q ℱ (fun t x => G x * Z t x) (fun w => G w.2 * u w) := by
  have ho : Observable ℱ (fun _ => G) := by
    obtain ⟨C,hC⟩ := hg.bound
    exact ⟨hg.measurable.comp measurable_snd,fun _ ht => (hg.later ht).past,
      C,fun _ => hC⟩
  refine ⟨ho.mul h.observable,hg.local_mul h.rate,?_⟩
  intro s t hs hst H hh
  simpa only [mul_assoc] using h.eq hs hst (hh.mul (hg.later hs))

omit mΩ in
theorem drift_neg (d : ℝ × Ω → ℝ) (t : ℝ) (x : Ω) :
    driftIntegral (fun w => -d w) t x = -driftIntegral d t x := by
  simp only [driftIntegral,accum,integral_neg]

end FengWangKac.Ito
