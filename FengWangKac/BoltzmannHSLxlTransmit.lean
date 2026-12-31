import FengWangKac.BoltzmannHSLxlKernels

/-! # The cylinder continuity equation passes to compact averages -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}

variable {a : ℝ → H} {A : Coordinates H E}

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {m : Measure E} [m.IsAddHaarMeasure]

variable {P : Game A} {q : Localizer m r}

variable {F : E → ℝ} {X : Cloud A Ω T C}
variable {Y : Type} [NormedAddCommGroup Y]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : Ω → Y} {Z : Ω → E} {G : E → Y → ℝ}

variable (q : Localizer m r) (X : Cloud A Ω T C)

variable (hY : ∀ t, 0 ≤ t → ∀ᵐ ω ∂X.μ t, ‖X.Y t ω‖ ≤ R)
variable (hB : ∀ t, 0 ≤ t → (∫ ω, ‖X.B t ω‖ ∂X.μ t) ≤ D)

include hY in
theorem Cloud.lift_test (hF : Continuous F) (ht : 0 ≤ t) :
    Integrable (fun z => F z * X.test (q.shift z) t) m ∧
      X.test (q.avg F) t = ∫ z, F z * X.test (q.shift z) t ∂m := by
  have hi := q.with_test hF (X.hm t ht) (hY t ht)
  have he := integral_integral_swap (f := fun ω z => F z * q.shift z (X.Y t ω)) hi
  simp only [integral_const_mul] at he
  refine ⟨?_,he⟩
  have hh := hi.integral_prod_right
  simpa only [test,integral_const_mul] using hh

include hY in
theorem Cloud.lift_response (hF : Continuous F) (ht : 0 ≤ t) :
    Integrable (fun z => F z * X.response (q.shift z) t) m ∧
      X.response (q.avg F) t = ∫ z, F z * X.response (q.shift z) t ∂m := by
  have hi := q.with_response hF (X.hm t ht) (hY t ht) (X.hb t ht)
  have he := integral_integral_swap (f := fun ω z =>
    F z * fderiv ℝ q.k (X.Y t ω-z) (X.B t ω)) hi
  simp only [response,q.derivative hF,q.shift_diff]
  simp only [integral_const_mul] at he
  exact ⟨by simpa only [integral_const_mul] using hi.integral_prod_right,he⟩

include hY hB in
theorem Cloud.transmit (hF : Continuous F)
    (he : ∀ z, X.Evolves (q.shift z)) :
    X.Evolves (q.avg F) := by
  obtain ⟨K,hK,_,hk⟩ := q.kernel_bound
  have hp (z : E) (t : ℝ) (ht : 0 ≤ t) :
      ‖F z * X.response (q.shift z) t‖ ≤ K*D * localWeight F R r z := by
    have hn : 0 ≤ localWeight F R r z :=
      indicator_nonneg (fun _ _ => norm_nonneg _) _
    simp only [response,q.shift_diff,← integral_const_mul]
    calc
      _ ≤ ∫ ω, K*‖X.B t ω‖ * localWeight F R r z ∂X.μ t := by
        refine norm_integral_le_of_norm_le ((X.hb t ht).norm.const_mul K |>.mul_const _) ?_
        filter_upwards [hY t ht] with ω hω
        exact point_bound (r := r) (G := fun x v => fderiv ℝ q.k x v) hk
          (fun x v hx => by simp [(q.vanish x hx).2]) F hω z _
      _ ≤ _ := by
        rw [integral_mul_const,integral_const_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB t ht) hK) hn
  obtain ⟨hd,hc⟩ := differentiate_halfline
    (F := fun z t => F z * X.test (q.shift z) t)
    (D := fun z t => F z * X.response (q.shift z) t)
    (fun t ht => (X.lift_test q hY hF ht).1)
    (fun t ht => (X.lift_response q hY hF ht).1)
    (fun z t ht => ((he z).derivative t ht).const_mul _)
    (fun z => continuousOn_const.mul (he z).continuous)
    ((local_int hF R r).const_mul (K*D)) hp
  refine ⟨fun t ht => ?_,hc.congr (fun s hs => (X.lift_response q hY hF hs).2)⟩
  rw [(X.lift_response q hY hF ht).2]
  exact (hd t ht).congr (fun s hs => (X.lift_test q hY hF hs).2)
    (X.lift_test q hY hF ht).2

end Transport
end FengWangKac.Boltzmann
