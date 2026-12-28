import FengWangKac.ItoSineQuotient

/-! # A finite-frequency identity for every member of a linear family -/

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

variable [IsFiniteMeasure Q]
omit [BorelSpace E] [SecondCountableTopology E]

theorem Family.sine_integrable (h : Family Q ℱ S) (hp : p ∈ S) (hr : 0 < r) (t : ℝ) :
    Integrable (fun x => sineSq r (p.2 t x)) Q := by
  have hm := (h (S.smul_mem (2*r) hp)).process.cos_integrable Q t
  simp only [sineSq_eq hr.ne']
  exact ((integrable_const 1).sub hm).const_mul _

theorem Family.frequency_eq (h : Family Q ℱ S) (hp : p ∈ S) (ht : 0 ≤ t) (hr : 0 < r) :
    (∫ x, sineSq r (p.2 t x) ∂Q) =
      ∫ w, Real.cos (2*r*p.2 w.1 w.2) * energy p.1 w ∂window Q 0 t := by
  have hq := h (S.smul_mem (2*r) hp)
  have he := hq.balance.cosine hq.process ht
  change (∫ x, 1 - Real.cos (2*r*p.2 t x) ∂Q) = ∫ w,
    Real.cos (2*r*p.2 w.1 w.2) * ‖(2*r) • p.1 w‖ ^ 2 / 2 ∂window Q 0 t at he
  simp_rw [sineSq_eq hr.ne']
  rw [integral_const_mul,he,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  rw [energy,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  field_simp

end FengWangKac.Ito
