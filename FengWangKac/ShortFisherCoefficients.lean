import FengWangKac.ShortFisher
import FengWangKac.PolynomialEntropyDissipation

/-!
# Uniform coefficients from the initial Gaussian upper parameter

The early Gaussian envelope bounds the inverse-square convolution.
Fisher regularization and Hardy's inequality give the same bound after
the initial interval. Entropy dissipation fixes the lower ellipticity
constant, including at time zero.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac

theorem InitialDensity.entropy_le_log_upper {a : InitialBounds} {f : Velocity → ℝ}
    (h : InitialDensity a f) : a.H₀ ≤ log a.L₀ := by
  have hle := integral_mono h.entropy_int (h.integrable.mul_const (log a.L₀))
    fun v => mul_le_mul_of_nonneg_left
      (log_le_log (h.pos v) ((le_abs_self _).trans (h.bounded v))) (h.nonneg v)
  rwa [h.entropy,integral_mul_const,h.mass,one_mul] at hle

theorem FluxWeight.inverse_square_integral {f : Velocity → ℝ} {K a : ℝ}
    (h : FluxWeight f K a) (hp : ∀ w, 0 ≤ f w) (y : Velocity) :
    Integrable (fun w => (‖w-y‖ ^ 2)⁻¹ * f w) ∧
      (∫ w, (‖w-y‖ ^ 2)⁻¹ * f w) ≤ 4*K * fluxEnvelopeMass a := by
  have hi := (fluxEnvelope_integrable h.pos y).const_mul (4*K)
  have hk := h.nonneg
  have he : ∀ᵐ w ∂volume, (‖w-y‖ ^ 2)⁻¹ * f w ≤ 4*K * fluxEnvelope a y w := by
    filter_upwards [h.inverse_distance_bounds y] with w hw
    rw [norm_sub_rev, ← div_eq_inv_mul, ← Real.norm_of_nonneg (hp w)]
    exact hw.2.trans (mul_le_mul_of_nonneg_right
      (div_le_self (by positivity) (one_le_pow₀ (bracket_ge_one y))) (fluxEnvelope_nonneg a y w))
  have hmeas : Measurable (fun w => (‖w-y‖ ^ 2)⁻¹) := by fun_prop
  have hI : Integrable (fun w => (‖w-y‖ ^ 2)⁻¹ * f w) := by
    refine hi.mono' (hmeas.aestronglyMeasurable.mul h.measurable) ?_
    filter_upwards [he] with w hw
    rwa [Real.norm_of_nonneg (mul_nonneg (by positivity) (hp w))]
  refine ⟨hI,(integral_mono_ae hI hi he).trans_eq ?_⟩
  rw [integral_const_mul,integral_fluxEnvelope h.pos]

namespace LocalLandauInputs

variable {L : ℝ}

theorem uniform_hardy_of_initial_upper (hL : 0 < L) :
    ∃ I > (0:ℝ), ∀ {a : InitialBounds}, a.L₀ = L → ∀ u, LocalLandauInputs a u →
      ∀ t, 0 ≤ t → ∀ y, Integrable (fun w => (‖w-y‖^2)⁻¹ * u t w) ∧
        (∫ w, (‖w-y‖^2)⁻¹ * u t w) ≤ I := by
  obtain ⟨I,hI,hi⟩ := fisher_after_short hL
  obtain ⟨A,hA,α,hα,hg⟩ := short_gaussian hL
  let D := 4*(A * exp (α/3) / (α/3)) * fluxEnvelopeMass (2*(α/3))
  refine ⟨max I D,hI.trans_le (le_max_left _ _),?_⟩
  intro a ha u h t ht y
  have hτ : 0 < 1/(128*π*L) := by positivity
  rcases le_total (1/(128*π*L)) t with h₁|h₁
  · obtain ⟨hj,hb⟩ := h.hardy (hτ.trans_le h₁) (hi ha u h t h₁) y
    exact ⟨hj,hb.trans (le_max_left _ _)⟩
  · have ht' : t ≤ 1/(64*π*L) := h₁.trans (by gcongr; norm_num)
    have hp (w) := (h.pos t ht w).le
    have hw := MomentGrowth.weight_of_upper (h.continuous t ht) hp hA hα (hg ha u h t ht ht')
    obtain ⟨hj,hb⟩ := hw.inverse_square_integral hp y
    exact ⟨hj,hb.trans (le_max_right _ _)⟩

theorem coefficients_of_initial_upper (hL : 0 < L) :
    ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ {a : InitialBounds}, a.L₀ = L →
      ∀ u, LocalLandauInputs a u → ∀ t, 0 ≤ t → Moment.Coefficients (u t) C c := by
  obtain ⟨I,_,hi⟩ := uniform_hardy_of_initial_upper hL
  obtain ⟨c,hc,hl⟩ := entropy_diffusion_lower (log L + log maxwellianScale + 3/2)
  refine ⟨FisherCoefficient.upper I,FisherCoefficient.upper_pos I,c,hc,?_⟩
  intro a ha u h t ht
  obtain ⟨l,h₁,U,h₂,_,_,hp,_⟩ := h.profile (t+1) (by linarith)
  have hw := (hp t ht (by linarith)).fluxWeight h₁ h₂
  have he := h.entropy_le_initial t ht
  have h₀ := h.initial.entropy_le_log_upper
  rw [ha] at h₀
  have hk := hl (u t) (h.positiveDensity t ht) (h.continuous t ht)
    (h.energy t ht) (h.entropy_integrable t ht) (by linarith only [he,h₀]) hw.landau_integrable
  have hx (p : Velocity) := FisherCoefficient.estimates (fun w => (h.pos t ht w).le)
    (h.mass t ht) (hi ha u h t ht) p (fun v => hw.landau_hasFDerivAt v p)
  exact ⟨fun p => (hx p).1,hk,fun v p => ((hx p).2 v).1,fun v p => ((hx p).2 v).2⟩

end LocalLandauInputs
end FengWangKac
