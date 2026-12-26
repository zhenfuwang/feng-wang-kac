import FengWangKac.ShortGaussian
import FengWangKac.ShortFisherFlux
import FengWangKac.ShortFisherPointwise
import FengWangKac.FisherMonotonicity

/-!
# Fisher regularization with constants from the initial Gaussian upper bound

On the short interval, the derivative of the square-root integral
controls Fisher information up to a uniform additive error. The mean
value theorem selects a time where this derivative is bounded, and
monotonicity of Fisher information gives the estimate at every later time.
-/

noncomputable section

open MeasureTheory Real Set Metric
open scoped InnerProductSpace

namespace FengWangKac.LocalLandauInputs
open ShortFisher

variable {A α τ L : ℝ}

/-- The production estimate after spatial integration. The positive-time
Gaussian lower bound and derivative bounds are only used to justify the
identities and are absent from the constants. -/
theorem fisher_vs_root_rate (hA : 0 < A) (hα : 0 < α) :
    ∃ b > (0:ℝ), ∃ C : ℝ, ∀ {a : InitialBounds} {u}, LocalLandauInputs a u →
      ∀ s, 0 < s → (∀ v, u s v ≤ A * exp (-α * ‖v‖^2)) →
        b * (∫ v, ‖logGradient (u s) v‖^2 * u s v) - C ≤ ∫ v, rate (u s) v := by
  obtain ⟨b,hb,D,hp⟩ := production_lower hA hα
  let E := fun v : Velocity => bracket v^3 * (√A * exp (-(α/2) * ‖v‖^2))
  have hi : Integrable E := MomentGrowth.gaussian_power 3 _ (half_pos hα)
  refine ⟨b,hb,|D| * ∫ v, E v,?_⟩
  intro a u h s hs hu
  obtain ⟨l,hl,M,hM,G,H,hb'⟩ := h.nearby s hs
  obtain ⟨hg,hf,hd⟩ := hb' s (mem_ball_self hs)
  have hw := hg.fluxWeight hl hM
  obtain ⟨idiv,hdiv⟩ := flux_integral hd hg.pos hf hw (by positivity)
  have hle (v : Velocity) :
      b * (‖logGradient (u s) v‖^2 * u s v) - |D| * E v ≤
        rate (u s) v - velocityDivergence (flux (u s)) v / 2 := by
    rw [flux_identity hd hg.pos hf hw, add_sub_cancel_left]
    refine le_trans (sub_le_sub_left ?_ _) (hp _ hg.toPositiveDensity hd hu hf v)
    have hv := bracket_pos v
    exact mul_le_mul (le_abs_self D)
      (mul_le_mul_of_nonneg_left (root_upper hA hu v) (pow_pos hv _).le)
      (mul_nonneg (pow_pos hv _).le (root_pos hg.pos v).le) (abs_nonneg _)
  have ir := (h.root_derivative s hs).1
  have hx := h.fisher_integrable hs
  have hmono := integral_mono ((hx.const_mul b).sub' (hi.const_mul |D|))
    (ir.sub' (idiv.div_const 2)) hle
  rw [integral_sub (hx.const_mul b) (hi.const_mul |D|), integral_const_mul,
    integral_const_mul,integral_sub ir (idiv.div_const 2),integral_div,hdiv,
    zero_div,sub_zero] at hmono
  exact hmono

/-- Any common Gaussian upper envelope on the second half of an
interval suffices to eliminate dependence on the initial Fisher value. -/
theorem fisher_after_gaussian (hA : 0 < A) (hα : 0 < α) (hτ : 0 < τ) :
    ∃ I > (0:ℝ), ∀ {a : InitialBounds} {u}, LocalLandauInputs a u →
      (∀ s ∈ Icc (τ/2) τ, ∀ v, u s v ≤ A * exp (-α * ‖v‖^2)) →
      ∀ t, τ ≤ t → (∫ v, ‖logGradient (u t) v‖^2 * u t v) ≤ I := by
  obtain ⟨b,hb,C,hc⟩ := fisher_vs_root_rate hA hα
  let E := fun v : Velocity => √A * exp (-(α/2) * ‖v‖^2)
  let U := (∫ v, E v) / (τ - τ/2)
  refine ⟨|(U+C)/b|+1,by positivity,?_⟩
  intro a u h hu t ht
  let m := fun s => ∫ v, root (u s) v
  have hmt (s) (hs : 0 < s) : HasDerivAt m (∫ v, rate (u s) v) s :=
    (h.root_derivative s hs).2
  have hτ' := half_pos hτ
  have hτ'' := half_lt_self hτ
  obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope m hτ''
    (fun r hr => (hmt r (hτ'.trans_le hr.1)).continuousAt.continuousWithinAt)
    (fun r hr => (hmt r (hτ'.trans hr.1)).differentiableAt.differentiableWithinAt)
  have hs' := hτ'.trans hs.1
  rw [(hmt s hs').deriv] at he
  have h₁ : (∫ v, rate (u s) v) ≤ U := by
    rw [he]
    apply div_le_div_of_nonneg_right _ (sub_pos.mpr hτ'').le
    have hi := hu τ ⟨hτ''.le,le_rfl⟩
    refine (sub_le_self _ (integral_nonneg fun v => (root_pos (h.pos _ hτ'.le) v).le)).trans ?_
    exact integral_mono (root_integrable (h.continuous τ hτ.le) hA hα hi)
      ((gaussian_integrable_velocity (half_pos hα)).const_mul _) (root_upper hA hi)
  have h₂ := (hc h s hs' (hu s ⟨hs.1.le,hs.2.le⟩)).trans h₁
  refine (h.fisher_antitone hs'.le (hτ.le.trans ht) (hs.2.le.trans ht)).trans ?_
  refine le_trans ?_ ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  rw [le_div_iff₀ hb]
  linarith only [h₂]

/-- The bound is uniform in the two logarithmic derivative parameters,
the initial entropy and the initial Fisher information. -/
theorem fisher_after_short (hL : 0 < L) :
    ∃ I > (0:ℝ), ∀ {a : InitialBounds}, a.L₀ = L → ∀ u, LocalLandauInputs a u →
      ∀ t : ℝ, 1/(128*π*L) ≤ t → (∫ v, ‖logGradient (u t) v‖^2 * u t v) ≤ I := by
  obtain ⟨A,hA,α,hα,hg⟩ := short_gaussian hL
  have ht : 0 < 1/(128*π*L) := by positivity
  obtain ⟨I,hI,hf⟩ := fisher_after_gaussian hA hα ht
  refine ⟨I,hI,?_⟩
  intro a ha u h
  apply hf h
  intro s hs
  refine hg ha u h s ((half_pos ht).le.trans hs.1) (hs.2.trans ?_)
  gcongr
  norm_num

end FengWangKac.LocalLandauInputs
