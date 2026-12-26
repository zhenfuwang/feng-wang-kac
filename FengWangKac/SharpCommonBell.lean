import FengWangKac.SharpCommonShift
import FengWangKac.SharpCommonSigned
import FengWangKac.SharpSmoothTransportGaussian

/-! # Stationary Gaussian majorants for translations -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff

namespace FengWangKac.Sharp.Common
variable {n : ℕ} {c R : ℝ} {F : Configuration n → ℝ}

def bell (c : ℝ) : Configuration n → ℝ := tensorDensity (fun v => exp (-c * ‖v‖^2))

theorem bell_pos (c : ℝ) (V : Configuration n) : 0 < bell c V :=
  tensorDensity_pos (fun _ => exp_pos _) V

theorem bell_eq (c : ℝ) (V : Configuration n) :
    bell c V = exp (c*n) * exp (-c * energy V) := by
  simpa [bell] using tensor_gaussian 1 c V

theorem bell_integrable (hc : 0 < c) : Integrable (bell (n := n) c) :=
  tensorDensity_integrable (gaussian_integrable_velocity hc)

theorem bell_input (n : ℕ) (hc : 0 < c) : RadialInput (bell (n := n) c) := by
  apply radialInput_product hc zero_lt_one
  · unfold bell tensorDensity
    fun_prop
  · exact fun V => (bell_pos _ V).le
  simp [bell]

theorem bell_transport (n : ℕ) (hc : 0 < c) (t : ℝ) :
    WeakTransport t (bell (n := n) c) (bell c) := by
  let p := ∫ V : Configuration n, bell c V
  have hp : 0 < p := by
    unfold p
    simp_rw [bell_eq]
    exact particle_gaussian_mass_pos (exp_pos _) hc
  let ψ := fun r => exp (c*n) * exp (-c*r) / maxwellianRadial n r
  have hM (r : ℝ) : 0 < maxwellianRadial n r :=
    mul_pos (pow_pos (inv_pos.mpr maxwellianScale_pos) _) (exp_pos _)
  have hψ : ContDiff ℝ ∞ ψ := ContDiff.div (by fun_prop)
    (maxwellianRadial_smooth n) fun r => (hM r).ne'
  have hψ₀ (r) (_ : 0 ≤ r) : 0 ≤ ψ r := div_nonneg (by positivity) (hM r).le
  have hx (V : Configuration n) : ψ (energy V) * tensorDensity maxwellian V = bell c V := by
    rw [tensorDensity_maxwellian,bell_eq]
    exact div_mul_cancel₀ _ (hM _).ne'
  have he := (maxwellian_stationary (N := n)).localized_radial hψ hψ₀ hp
    (integral_congr_ae (ae_of_all _ hx))
  have hy : bell c =ᵐ[volume] (fun V : Configuration n =>
      p * localizedDensity (ψ ∘ energy) (tensorDensity maxwellian) p V) := by
    refine ae_of_all _ fun V => ?_
    change bell c V = p * localizedDensity (ψ ∘ energy) (tensorDensity maxwellian) p V
    rw [localizedDensity,mul_div_cancel₀ _ hp.ne',Function.comp_apply,hx]
  exact ⟨bell_input n hc,p,_,hp.le,he,hy,hy⟩

theorem bell_anti {d : ℝ} (h : d ≤ c) (V : Configuration n) : bell c V ≤ bell d V := by
  unfold bell tensorDensity
  refine prod_le_prod (fun _ _ => (exp_pos _).le) (fun i _ => exp_le_exp.mpr ?_)
  exact mul_le_mul_of_nonneg_right (neg_le_neg h) (sq_nonneg _)

theorem bell_shift (hc : 0 < c) (V : Configuration n) {w : Velocity} (hw : ‖w‖ ≤ R) :
    bell c (shift w V) ≤ exp (c*R^2)^n * bell (c/2) V := by
  have hn : (∏ _ : Fin n, exp (c*R^2)) = exp (c*R^2)^n := by simp
  unfold bell tensorDensity
  rw [← hn,← prod_mul_distrib]
  refine prod_le_prod (fun _ _ => (exp_pos _).le) (fun i _ => ?_)
  rw [← exp_add,exp_le_exp,shift_apply]
  have h := (norm_le_norm_add_norm_sub' (V i) (V i+w)).trans
    (add_le_add le_rfl (by simpa using hw : ‖V i - (V i+w)‖ ≤ R))
  have hj : ‖V i‖^2 ≤ 2*‖V i+w‖^2 + 2*R^2 := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,sq_nonneg (‖V i+w‖-R)]
  linarith only [mul_le_mul_of_nonneg_left hj hc.le]

def GaussMajor (F : Configuration n → ℝ) : Prop :=
  ∃ c > (0:ℝ), ∃ A > (0:ℝ), ∀ V, |F V| ≤ A * bell c V

theorem GaussMajor.shifted (h : GaussMajor F) (w : Velocity) : GaussMajor (F ∘ shift w) := by
  obtain ⟨c,hc,A,hA,h⟩ := h
  refine ⟨_,half_pos hc,A * exp (c*‖w‖^2)^n,by positivity,fun V => ?_⟩
  rw [mul_assoc]
  exact (h _).trans (mul_le_mul_of_nonneg_left (bell_shift hc V le_rfl) hA.le)

theorem GaussMajor.input (h : GaussMajor F) (hf : Continuous F) (hp : ∀ V, 0 ≤ F V) :
    RadialInput F := by
  obtain ⟨c,hc,A,hA,h⟩ := h
  have hu := (bell_input n hc).scale hA.le
  obtain ⟨W,hw⟩ := hu.upper
  refine ⟨hu.integrable.mono' hf.aestronglyMeasurable (ae_of_all _ fun V => ?_),
    ae_of_all _ hp,W,?_⟩
  · rw [Real.norm_eq_abs]
    exact h V
  filter_upwards [hw] with V hv
  exact (le_abs_self _).trans ((h V).trans hv)

end FengWangKac.Sharp.Common
