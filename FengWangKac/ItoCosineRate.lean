import FengWangKac.ItoSineFourth

/-! # Integrable cosine rates on every subinterval -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {M L : ℝ → Ω → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {u v : ℝ × Ω → E}
variable {S R : Space Ω E} {p q : Pair Ω E}

def cosineRate (p : Pair Ω E) (r : ℝ) (w : ℝ × Ω) :=
  Real.cos (2*r*p.2 w.1 w.2) * energy p.1 w

omit [BorelSpace E] [SecondCountableTopology E] [NormedSpace ℝ E] in
theorem Sound.cosine_rate (h : Sound Q ℱ p) (r : ℝ) : Local Q (cosineRate p r) := by
  intro T ht
  exact (h.field.integrable T ht).bdd_mul
    ((measurable_const.mul h.process.joint).cos.aestronglyMeasurable)
    ⟨1,fun w => (Real.norm_eq_abs _).trans_le (Real.abs_cos_le_one _)⟩

omit [BorelSpace E] [SecondCountableTopology E] in
theorem Family.frequency_interval [IsFiniteMeasure Q] (h : Family Q ℱ S)
    (hp : p ∈ S) (hz : p.2 s = 0) (hs : 0 ≤ s) (hst : s ≤ t) (hr : 0 < r) :
    (∫ x, sineSq r (p.2 t x) ∂Q) = ∫ w, cosineRate p r w ∂window Q s t := by
  have he := window_add hs hst ((h hp).cosine_rate r t (hs.trans hst))
  have h₁ : (∫ w, cosineRate p r w ∂window Q 0 s) = 0 := by
    rw [show (∫ w, cosineRate p r w ∂window Q 0 s) =
      ∫ x, sineSq r (p.2 s x) ∂Q from (h.frequency_eq hp hs hr).symm,hz]
    simp [sineSq]
  rw [h₁,zero_add] at he
  exact (h.frequency_eq hp (hs.trans hst) hr).trans he

end FengWangKac.Ito
