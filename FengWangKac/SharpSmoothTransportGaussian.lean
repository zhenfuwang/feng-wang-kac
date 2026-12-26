import FengWangKac.SharpSmoothTransportInput
import FengWangKac.SharpSmoothRatios
import FengWangKac.ParticleEnvelopeRadial

/-!
# Radial bounds for the initial products

Multiplying the denominator by a linear exponential leaves a Gaussian
upper bound. This gives an integrable radial majorant even for high
powers of the initial likelihood ratio.
-/

noncomputable section
open MeasureTheory Real Finset

namespace FengWangKac.Sharp

variable {N : ℕ} {l L D r : ℝ} {f g : Velocity → ℝ} {F : Configuration N → ℝ}

theorem radialInput_product (hl : 0 < l) (hL : 0 < L)
    (hf : Continuous F) (hp : ∀ V, 0 ≤ F V)
    (hb : ∀ V, F V ≤ tensorDensity (fun v => L * exp (-l * ‖v‖^2)) V) :
    RadialInput F := by
  let C := L ^ N * exp (l * N)
  have hC : 0 < C := by unfold C; positivity
  let W : RadialWeight N := ⟨fun x => C * exp (-l*x),by fun_prop,
    fun _ _ => by positivity,Integrable.of_integral_ne_zero (particle_gaussian_mass_pos hC hl).ne'⟩
  have he (V) : F V ≤ W.density V := (hb V).trans_eq (tensor_gaussian L l V)
  refine ⟨?_,ae_of_all _ hp,W,ae_of_all _ he⟩
  refine W.integrable.mono' hf.aestronglyMeasurable (ae_of_all _ fun V => ?_)
  rw [Real.norm_of_nonneg (hp V)]
  exact he V

theorem radialInput_density (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f)
    (hc : Continuous f) (N : ℕ) : RadialInput (tensorDensity (N := N) f) := by
  apply radialInput_product hl hL
  · unfold tensorDensity
    fun_prop
  · exact fun V => (tensorDensity_pos hf.pos V).le
  intro V
  exact prod_le_prod (fun _ _ => (hf.pos _).le) (fun _ _ => (hf.pointwise_bounds hc _).2)

theorem product_ratio_bound (hf : PositiveDensity f) (hg : PositiveDensity g)
    (hD : 0 ≤ D) (hr : 0 ≤ r)
    (hb : ∀ v, f v ≤ g v * exp (D * bracket v)) (V : Configuration N) :
    |tensorDensity f V / tensorDensity g V - 1| ^ r * tensorDensity g V ≤
      tensorDensity (fun v => exp (r*D*bracket v) * g v) V := by
  let E := tensorDensity (fun v => exp (D * bracket v)) V
  have hx : 1 ≤ E := by
    have h₁ : (∏ _i : Fin N, (1:ℝ)) ≤ E :=
      prod_le_prod (fun _ _ => zero_le_one) (fun _ _ => one_le_exp (mul_nonneg hD (bracket_pos _).le))
    simpa using h₁
  have hy : tensorDensity f V / tensorDensity g V ≤ E := by
    rw [div_le_iff₀ (tensorDensity_pos hg.pos V),mul_comm]
    unfold E tensorDensity
    rw [← prod_mul_distrib]
    exact prod_le_prod (fun _ _ => (hf.pos _).le) (fun _ _ => hb _)
  have hz : |tensorDensity f V / tensorDensity g V - 1| ≤ E := by
    have hp := div_pos (tensorDensity_pos hf.pos V) (tensorDensity_pos hg.pos V)
    rw [abs_le]
    constructor <;> linarith only [hx,hy,hp]
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hz hr)
    (tensorDensity_pos hg.pos V).le).trans_eq ?_
  unfold E tensorDensity
  rw [prod_mul_distrib,← Real.exp_sum,← Real.exp_mul,← Real.exp_sum,Finset.sum_mul]
  congr 2
  exact sum_congr rfl fun _ _ => by ring

theorem weighted_gaussian (hl : 0 < l) (hL : 0 < L) (hg : GaussianProfile l L g)
    (hc : Continuous g) (d : ℝ) (v : Velocity) :
    exp (d*bracket v) * g v ≤ (L*exp (l/2 + d^2/(2*l))) * exp (-(l/2) * ‖v‖^2) := by
  refine (mul_le_mul_of_nonneg_left (hg.pointwise_bounds hc v).2 (exp_pos _).le).trans ?_
  rw [mul_left_comm,← Real.exp_add,mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (linear_gaussian hl d v))
    hL.le

end FengWangKac.Sharp
