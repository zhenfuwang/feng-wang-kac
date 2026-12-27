import FengWangKac.BoltzmannCenter

/-! # Cancellation of the two projections for an integrable pair increment -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {V : Configuration n} {p : Pair} {z u : Velocity}
  {σ τ : Direction} {r s : ℝ}
variable {W : Rate} {F : Configuration n → ℝ} {f : Velocity → ℝ}

variable {g φ : Velocity → ℝ} {L C : ℝ}


theorem Jump.antisymmetric {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (J : Jump μ) {H : α × Direction → ℝ} (h : ∀ x, H (J.flip x) = -H x) :
    (∫ x, H x ∂J.law) = 0 := by
  have he := J.balanced.integral_comp' H
  simp only [h,integral_neg] at he
  linarith only [he]

def PairIntegrable (W : Rate) (f : Velocity → ℝ) : Prop :=
  Integrable (W.pair.move (product f f)) W.pair.law

theorem pairIntegrable_of_bounded (hw : W.pair.Bounded L) (hf : Integrable f) :
    PairIntegrable W f :=
  hw.move (f := product f f) (hf.mul_prod hf)

namespace PairIntegrable

theorem generator (h : PairIntegrable W f) : Integrable (W.pair.generator (product f f)) :=
  (W.pair.law_integrable.mp h).integral_prod_left

theorem generator_mass (h : PairIntegrable W f) :
    (∫ p, W.pair.generator (product f f) p) = 0 :=
  (Jump.disintegrate (J := W.pair) h).symm.trans
    (W.pair.antisymmetric (W.pair.move_flip _))

theorem projection_integrable (h : PairIntegrable W f) (hf : PositiveDensity f) :
    Integrable (fun v => projection W f v * f v) := by
  simp_rw [projection_product hf]
  exact h.generator.integral_prod_left

theorem projection_mass (h : PairIntegrable W f) (hf : PositiveDensity f) :
    (∫ v, projection W f v * f v) = 0 := by
  simp_rw [projection_product hf,Q]
  exact (integral_prod _ h.generator).symm.trans h.generator_mass

theorem row (h : PairIntegrable W f) (hf : PositiveDensity f) :
    ∀ᵐ v ∂volume, Integrable (fun w => excess W f (v,w) * f w) := by
  filter_upwards [h.generator.prod_right_ae] with v hv
  apply (hv.div_const (f v)).congr
  filter_upwards with w
  rw [← excess_product hf,product]
  field_simp [(hf.pos v).ne']

theorem centered_row (h : PairIntegrable W f) (hf : PositiveDensity f) (v : Velocity)
    (hi : Integrable (fun w => excess W f (v,w) * f w)) :
    Integrable (fun w => centered W f (v,w) * f w) ∧
    (∫ w, centered W f (v,w) * f w) = 0 := by
  have hj := hf.integrable.const_mul (projection W f v)
  have hk := h.projection_integrable hf
  simp only [centered,sub_mul]
  refine ⟨(hi.sub hj).sub hk,?_⟩
  rw [integral_sub (hi.sub' hj) hk,integral_sub hi hj,integral_const_mul,
    hf.mass,h.projection_mass hf,mul_one,sub_zero]
  exact sub_self _

theorem centered_rows (h : PairIntegrable W f) (hf : PositiveDensity f) :
    ∀ᵐ v ∂volume, Integrable (fun w => centered W f (v,w) * f w) ∧
      (∫ w, centered W f (v,w) * f w) = 0 :=
  (h.row hf).mono fun v => h.centered_row hf v

theorem centered_columns (h : PairIntegrable W f) (hf : PositiveDensity f) :
    ∀ᵐ w ∂volume, Integrable (fun v => centered W f (v,w) * f v) ∧
      (∫ v, centered W f (v,w) * f v) = 0 := by
  have he (v w : Velocity) : centered W f (v,w) = centered W f (w,v) :=
    centered_swap W f (w,v)
  filter_upwards [h.centered_rows hf] with w hw
  simpa only [he w] using hw

end PairIntegrable
end FengWangKac.Boltzmann
