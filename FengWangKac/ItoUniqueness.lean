import FengWangKac.ItoIsometry

/-! # Uniqueness of the integral at a fixed time -/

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

theorem Family.unique (h : Family Q ℱ S) (hp : p ∈ S) (hq : q ∈ S) (ht : 0 ≤ t)
    (he : p.1 =ᵐ[window Q 0 t] q.1) : p.2 t =ᵐ[Q] q.2 t := by
  have hi : Integrable (fun x => (p.2 t x - q.2 t x)^2) Q :=
    h.square_integrable (S.sub_mem hp hq) ht
  have hz : (∫ x, (p.2 t x - q.2 t x)^2 ∂Q) = 0 := by
    rw [h.dist_isometry hp hq ht]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [he] with w hw
    simp [hw]
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp hz] with x hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

end FengWangKac.Ito
