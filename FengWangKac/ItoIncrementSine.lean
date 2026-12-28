import FengWangKac.ItoCosineRate

/-! # Exact evolution of bounded fourth-moment probes -/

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

def fourthRate (p : Pair Ω E) (r : ℝ) (w : ℝ × Ω) :=
  (r^2)⁻¹ * (cosineRate p r w - cosineRate p (2*r) w)

omit [BorelSpace E] [SecondCountableTopology E]
variable [IsFiniteMeasure Q]

omit [IsFiniteMeasure Q] [NormedSpace ℝ E] in
theorem Sound.fourth_rate (h : Sound Q ℱ p) (r : ℝ) : Local Q (fourthRate p r) :=
  fun T ht => (((h.cosine_rate r).sub (h.cosine_rate (2*r))) T ht).const_mul _

theorem Family.sineFourth_integrable (h : Family Q ℱ S) (hp : p ∈ S) (hr : 0 < r) (t : ℝ) :
    Integrable (fun x => sineFourth r (p.2 t x)) Q := by
  simp_rw [sineFourth_eq hr]
  exact ((h.sine_integrable hp hr t).sub (h.sine_integrable hp (by positivity : 0 < 2*r) t)).const_mul _

theorem Family.fourth_interval (h : Family Q ℱ S) (hp : p ∈ S)
    (hz : p.2 s = 0) (hs : 0 ≤ s) (hst : s ≤ t) (hr : 0 < r) :
    (∫ x, sineFourth r (p.2 t x) ∂Q) = ∫ w, fourthRate p r w ∂window Q s t := by
  simp_rw [sineFourth_eq hr,fourthRate]
  rw [integral_const_mul,integral_const_mul,
    integral_sub (h.sine_integrable hp hr t) (h.sine_integrable hp (by positivity : 0 < 2*r) t),
    integral_sub (((h hp).cosine_rate r).interval hs hst)
      (((h hp).cosine_rate (2*r)).interval hs hst),
    h.frequency_interval hp hz hs hst hr,
    h.frequency_interval hp hz hs hst (by positivity : 0 < 2*r)]

end FengWangKac.Ito
