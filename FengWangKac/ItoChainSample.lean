import FengWangKac.ItoScalarMesh

/-! # Exact integration of the divided difference along a primitive -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}
open KacProcess.Grid
variable {n k : ℕ}

variable {f g : ℝ → ℝ}

def incrementSlope (f : ℝ → ℝ) (s t : ℝ) (n : ℕ) (r : ℝ) : ℂ :=
  chord (f (left s t n r)) (f (right s t n r))

theorem slope_measurable (hf : Measurable f) (s t : ℝ) (n : ℕ) :
    Measurable (incrementSlope f s t n) := by
  let p := fun r => (f (left s t n r),f (right s t n r))
  have hp : Measurable p := (hf.comp (left_measurable s t n)).prodMk
    (hf.comp (right_measurable s t n))
  change Measurable ((fun w : ℝ × ℝ => chord w.1 w.2) ∘ p)
  exact chord_continuous.measurable.comp hp

theorem slope_integrable (hf : Measurable f) (hi : IntegrableOn g (Ioc s t)) (n : ℕ) :
    IntegrableOn (fun r => incrementSlope f s t n r * (g r : ℂ)) (Ioc s t) :=
  hi.integrable.ofReal.bdd_mul (slope_measurable hf s t n).aestronglyMeasurable
    ⟨1,fun _ => norm_chord _ _⟩

theorem chain_sample (hs : 0 ≤ s) (hst : s ≤ t)
    (hf : Measurable f) (hi : IntegrableOn g (Ioc s t))
    (he : ∀ a b, s ≤ a → a ≤ b → b ≤ t → f b - f a = ∫ r in Ioc a b, g r) (n : ℕ) :
    phase (f t) - phase (f s) =
      ∫ r in Ioc s t, incrementSlope f s t n r * (g r : ℂ) := by
  refine scalar_mesh hs hst (slope_integrable hf hi n) n ?_
  intro a b ha hab hb hp
  rw [← chord_mul,he a b ha hab hb,← integral_complex_ofReal,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hp] with r hr
  rw [incrementSlope,hr.1,hr.2]

end FengWangKac.Ito
