import FengWangKac.SharpBorelEntropy
import FengWangKac.SharpLabelsRatio

/-! # Comparison of the product law and particle volume for a positive density -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology ENNReal

namespace FengWangKac.Sharp.Borel

variable {E G : Type*} [MeasurableSpace E] [MeasurableSpace G]
    {μ : Measure E} {ν : Measure G} {g : E → G}
    {n k r : ℕ} {p M : ℝ}
variable {f : Velocity → ℝ} {R : Configuration n → ℝ}

def liftDensity (f : Velocity → ℝ) (R : Configuration n → ℝ) (V : Configuration n) :=
  tensorDensity f V * R V

theorem reference_eq (hf : PositiveDensity f) (n : ℕ) :
    iid (hf.law : Measure Velocity) n = weighted volume (tensorDensity f) :=
  (hf.tensor_law n).symm

theorem volume_ac (hf : PositiveDensity f) (n : ℕ) :
    (volume : Measure (Configuration n)) ≪ iid (hf.law : Measure Velocity) n := by
  rw [reference_eq]
  exact withDensity_absolutelyContinuous'
    (tensorDensity_integrable hf.integrable).aemeasurable.ennreal_ofReal
    (ae_of_all _ fun V => (ENNReal.ofReal_pos.mpr (tensorDensity_pos hf.pos V)).ne')

theorem reference_integral (hf : PositiveDensity f) (R : Configuration n → ℝ) :
    (∫ V, R V ∂iid (hf.law : Measure Velocity) n) = ∫ V, liftDensity f R V := by
  rw [reference_eq,integral_weighted (tensorDensity_integrable hf.integrable)
    (ae_of_all _ fun V => (tensorDensity_pos hf.pos V).le)]
  rfl

theorem reference_integrable (hf : PositiveDensity f) :
    Integrable R (iid (hf.law : Measure Velocity) n) ↔ Integrable (liftDensity f R) := by
  rw [reference_eq,integrable_weighted (tensorDensity_integrable hf.integrable)
    (ae_of_all _ fun V => (tensorDensity_pos hf.pos V).le)]
  rfl

theorem lift_div (hf : PositiveDensity f) (V : Configuration n) :
    liftDensity f R V / tensorDensity f V = R V :=
  mul_div_cancel_left₀ _ (tensorDensity_pos hf.pos V).ne'

theorem lift_entropy (hf : PositiveDensity f) :
    entropyDensity (liftDensity f R) (tensorDensity f) =
      liftDensity f (fun V => R V * log (R V)) := by
  funext V
  rw [entropyDensity,lift_div hf,liftDensity,liftDensity,mul_assoc]

theorem lift_power (hf : PositiveDensity f) (p : ℝ) :
    powerDensity (liftDensity f R) (tensorDensity f) p =
      liftDensity f (fun V => R V ^ p) := by
  funext V
  rw [powerDensity,lift_div hf,liftDensity]

end FengWangKac.Sharp.Borel
