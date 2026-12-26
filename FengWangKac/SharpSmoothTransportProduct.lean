import FengWangKac.SharpSmoothTransportGaussian
import FengWangKac.SharpSmoothTransportPower

/-!
# Contraction at the initial product pair

The pointwise convolution comparison controls the ratio, including at
large velocities. Together with the Gaussian estimates this places all
three initial densities in the domain of the weak comparison theorem.
-/

noncomputable section
open Real MeasureTheory Finset

namespace FengWangKac.Sharp

variable {N : ℕ} {l L D r h G H t : ℝ} {f g : Velocity → ℝ}
  {F P : ℝ → Configuration N → ℝ}

theorem radialInput_deviation (hl : 0 < l) (hL : 0 < L) (hf : PositiveDensity f)
    (hg : GaussianProfile l L g) (hc : Continuous f) (hd : Continuous g) (hD : 0 ≤ D)
    (hr : 0 < r) (hb : ∀ v, f v ≤ g v * exp (D * bracket v)) (N : ℕ) :
    RadialInput (deviationCost (N := N) r (tensorDensity f) (tensorDensity g)) := by
  apply radialInput_product (half_pos hl)
    (show 0 < L * exp (l/2 + (r*D)^2/(2*l)) by positivity)
  · have h₁ : Continuous (tensorDensity (N := N) f) := by unfold tensorDensity; fun_prop
    have h₂ : Continuous (tensorDensity (N := N) g) := by unfold tensorDensity; fun_prop
    have h₃ := h₁.div h₂ (fun V => (tensorDensity_pos hg.pos V).ne')
    exact ((h₃.sub continuous_const).abs.rpow_const (fun _ => Or.inr hr.le)).mul h₂
  · exact fun V => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (tensorDensity_pos hg.pos V).le
  intro V
  refine (product_ratio_bound hf hg.toPositiveDensity hD hr.le hb V).trans ?_
  exact prod_le_prod (fun _ _ => mul_nonneg (exp_pos _).le (hg.pos _).le)
    (fun _ _ => weighted_gaussian hl hL hg hd (r*D) _)

theorem smooth_deviation_contraction (hN : 0 < N) (hl : 0 < l) (hL : 0 < L)
    (hf : GaussianProfile l L f) (hc : Differentiable ℝ f) (hb : FluxBounds f G H)
    (hh : 0 < h) (hh' : h ≤ 1) (hr : 1 < r)
    (hF : IsWeakKacSolution F) (hP : IsWeakKacSolution P)
    (h₀ : F 0 =ᵐ[volume] tensorDensity f) (h₁ : P 0 =ᵐ[volume] tensorDensity (smooth h f))
    (ht : 0 ≤ t) :
    Integrable (deviationCost r (F t) (P t)) ∧
    (∫ V, deviationCost r (F t) (P t) V) ≤
      ∫ V : Configuration N, deviationCost r (tensorDensity f) (tensorDensity (smooth h f)) V := by
  have hg := smooth_profile hl hL hf hc.continuous hh hh'
  have hd := (smooth_contDiff hc.continuous hh).continuous
  have hl' : 0 < l * exp (-2*L) / 2 := by positivity
  have hL' : 0 < 2*L * exp l := by positivity
  have hG := hb.gradient_nonneg
  have hw (v) : f v ≤ smooth h f v * exp (2*G*h*bracket v) :=
    (div_le_iff₀ (shiftFactor_pos _ _ _)).mp (smooth_near hc hf.pos hb hh hh' v).1
  have hm := radialInput_deviation hl' hL' hf.toPositiveDensity hg hc.continuous hd
    (show 0 ≤ 2*G*h by positivity) (zero_lt_one.trans hr) hw N
  have x := WeakTransport.of_solution hF (radialInput_density hl hL hf hc.continuous N) h₀ t
  have y := WeakTransport.of_solution hP (radialInput_density hl' hL' hg hd N) h₁ t
  exact x.deviation_contraction y hN ht hr (ae_of_all _ (tensorDensity_pos hg.pos)) hm

end FengWangKac.Sharp
