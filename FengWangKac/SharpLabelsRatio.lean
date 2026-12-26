import FengWangKac.SharpSmoothProductLaw
import FengWangKac.SharpLocalWeighted
import FengWangKac.SharpTailBasic
import FengWangKac.SharpLocalSecond

/-!
# Changing a Lebesgue density to a likelihood under the reference product

Strict positivity of the one-velocity density allows pointwise division
by its full product. The change of measure preserves the mass and
transports both integrability and the exact entropy and power integrals.
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp
open Rosenthal

variable {m : ℕ} {F : Configuration m → ℝ} {f : Velocity → ℝ} {p : ℝ}

def labelRatio (F : Configuration m → ℝ) (f : Velocity → ℝ) (V : Configuration m) :=
  F V / tensorDensity f V

theorem ratio_integral (hf : PositiveDensity f) (h : Configuration m → ℝ) :
    (∫ V, labelRatio F f V * h V ∂law (hf.law : Measure Velocity) m) =
      ∫ V, F V * h V := by
  unfold law
  rw [← hf.tensor_law]
  change (∫ V, labelRatio F f V * h V ∂weighted volume (tensorDensity f)) = _
  rw [integral_weighted (tensorDensity_integrable hf.integrable)
    (ae_of_all _ fun V => (tensorDensity_pos hf.pos V).le)]
  simp only [labelRatio,← mul_assoc,mul_div_cancel₀ _ (tensorDensity_pos hf.pos _).ne']

theorem ratio_properties (hF : EntropyPair F (tensorDensity f)) (hf : PositiveDensity f) :
    let μ := law (hf.law : Measure Velocity) m
    let r := labelRatio F f
    0 ≤ᵐ[μ] r ∧ Integrable r μ ∧ (∫ V, r V ∂μ) = 1 ∧
      Integrable (fun V => r V * log (r V)) μ ∧
      (∫ V, r V * log (r V) ∂μ) = totalEntropy F (tensorDensity f) := by
  intro μ r
  have hr : μ = weighted volume (tensorDensity f) := hf.tensor_law m |>.symm
  have hs : μ ≪ volume := by rw [hr,weighted]; exact withDensity_absolutelyContinuous _ _
  have hm : (∫ V, r V ∂μ) = 1 := by
    simpa only [mul_one] using (ratio_integral (F := F) hf (fun _ => 1)).trans
      (by simpa using hF.mass : (∫ V, F V * 1) = 1)
  refine ⟨?_,Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero),hm,?_,?_⟩
  · filter_upwards [hs.ae_le hF.nonneg] with V hv
    exact div_nonneg hv (tensorDensity_pos hf.pos V).le
  · rw [hr,integrable_weighted (tensorDensity_integrable hf.integrable)
      (ae_of_all _ fun V => (tensorDensity_pos hf.pos V).le)]
    simp only [r,labelRatio,← mul_assoc,mul_div_cancel₀ _ (tensorDensity_pos hf.pos _).ne']
    exact hF.integrable
  · exact ratio_integral hf (fun V => log (r V))

theorem ratio_power (hf : PositiveDensity f) (hi : Integrable (powerDensity F (tensorDensity f) p)) :
    let μ := law (hf.law : Measure Velocity) m
    let r := labelRatio F f
    Integrable (fun V => r V ^ p) μ ∧
      (∫ V, r V ^ p ∂μ) = ∫ V, powerDensity F (tensorDensity f) p V := by
  intro μ r
  have hr : μ = weighted volume (tensorDensity f) := hf.tensor_law m |>.symm
  have hb : 0 ≤ᵐ[volume] (tensorDensity (N := m) f) :=
    ae_of_all _ fun V => (tensorDensity_pos hf.pos V).le
  rw [hr,integrable_weighted (tensorDensity_integrable hf.integrable) hb,
    integral_weighted (tensorDensity_integrable hf.integrable) hb]
  exact ⟨hi,rfl⟩

end FengWangKac.Sharp
