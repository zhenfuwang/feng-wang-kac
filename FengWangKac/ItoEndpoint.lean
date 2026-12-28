import FengWangKac.ItoSampling

/-! # Summation for product balances evaluated at opposite endpoints -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}
open KacProcess.Grid
variable {n k : ℕ}

def Endpoints (Q : Measure Ω) (s t : ℝ) (f : ℝ → ℂ)
    (Y Z : ℝ → Ω → ℂ) (u v : ℝ × Ω → ℂ) : Prop :=
  ∀ ⦃a b : ℝ⦄, s ≤ a → a ≤ b → b ≤ t →
    f b - f a = ∫ w, (Y a w.2 * u w + Z b w.2 * v w) ∂window Q a b

theorem Endpoints.mesh [IsFiniteMeasure Q] {f : ℝ → ℂ} (h : Endpoints Q s t f Y Z u v)
    (hs : 0 ≤ s) (hst : s ≤ t) (hy : Observable ℱ Y) (hz : Observable ℱ Z)
    (hu : Integrable u (window Q s t)) (hv : Integrable v (window Q s t)) (n : ℕ) :
    f t - f s = (∫ w, Y (left s t n w.1) w.2 * u w ∂window Q s t) +
      ∫ w, Z (right s t n w.1) w.2 * v w ∂window Q s t := by
  have i := hy.sample_int hu (left_measurable s t n)
  have j := hz.sample_int hv (right_measurable s t n)
  rw [← integral_add i j]
  refine telescope_cells hs hst f (i.add j) n ?_
  intro k
  have ha : s ≤ node s t n k := (clip_mem hst _).1
  have hb : node s t n (k+1) ≤ t := (clip_mem hst _).2
  rw [h ha (node_mono s t n (Nat.le_succ k)) hb]
  apply integral_congr_ae
  filter_upwards [cell_ae Q hst n k] with w hw
  simp only [hw.1,hw.2]

end FengWangKac.Ito
