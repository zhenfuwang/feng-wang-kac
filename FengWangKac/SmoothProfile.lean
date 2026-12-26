import FengWangKac.SmoothProfileEnvelope
import FengWangKac.SmoothProfileLimit

/-!
# Smooth approximation with uniform score and Hessian bounds

Smooth the logarithm at scale 1/(n+1), exponentiate, then divide by the
total mass. Discarding a finite number of terms keeps the mass between
one half and two. All constants in the estimates depend only on the input
bounds. The score is allowed to have a discontinuous derivative.
-/

noncomputable section
open MeasureTheory Real Filter Set InnerProductSpace
open scoped ContDiff Topology

namespace FengWangKac

namespace SmoothProfile

variable {f : Velocity → ℝ} {l L G H : ℝ} {n : ℕ}

def density (f : Velocity → ℝ) (n : ℕ) (v : Velocity) := raw f n v / normalizer f n

theorem profile (hl : 0 < l) (hL : 0 < L) (h : GaussianProfile l L f)
    (hc : Continuous f) (hn : normalizer f n ∈ Icc (1/2) 2) :
    GaussianProfile (l * exp (-2*L) / 2) (2*L * exp l) (density f n) := by
  have hp : 0 < normalizer f n := lt_of_lt_of_le (by norm_num) hn.1
  refine ⟨⟨fun v => div_pos (raw_pos f n v) hp, ?_⟩,ae_of_all _ fun v => ?_,
    ae_of_all _ fun v => ?_⟩
  · unfold density
    rw [integral_div,show (∫ v, raw f n v) = normalizer f n from rfl,div_self hp.ne']
  · have he : 2*L ≤ 2*L * exp l :=
      le_mul_of_one_le_right (by positivity) (one_le_exp hl.le)
    have hh := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg he) (sq_nonneg ‖v‖))
    calc
      _ ≤ l * exp (-2*L) / 2 * exp (-(2*L) * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = l * exp (-2*L) * exp (-(2*L) * ‖v‖ ^ 2) / 2 := by ring
      _ ≤ raw f n v / 2 := div_le_div_of_nonneg_right (raw_bounds hl hL h hc n v).1 (by norm_num)
      _ ≤ _ := div_le_div_of_nonneg_left (raw_pos f n v).le hp hn.2
  · have he : l * exp (-2*L) / 2 ≤ l/2 :=
      div_le_div_of_nonneg_right
        (mul_le_of_le_one_right hl.le (exp_le_one_iff.mpr (by linarith))) (by norm_num)
    have hh := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg he) (sq_nonneg ‖v‖))
    calc
      _ ≤ raw f n v / (1/2) :=
        div_le_div_of_nonneg_left (raw_pos f n v).le (by norm_num) hn.1
      _ ≤ L * exp l * exp (-(l/2) * ‖v‖ ^ 2) / (1/2) :=
        div_le_div_of_nonneg_right (raw_bounds hl hL h hc n v).2 (by norm_num)
      _ = 2*L * exp l * exp (-(l/2) * ‖v‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)

theorem score (hd : Differentiable ℝ (logDensity f)) (hb : FluxBounds f G H)
    (hn : 0 < normalizer f n) : logGradient (density f n) = average n (logGradient f) := by
  have hh : ContDiff ℝ 1 (logDensity f) := by
    refine contDiff_one_iff_fderiv.mpr ⟨hd, ?_⟩
    simpa only [Function.comp_def,logGradient,gradient,LinearIsometryEquiv.apply_symm_apply]
      using (toDual ℝ Velocity).continuous.comp hb.diff.continuous
  have he : logDensity (density f n) =
      fun v => average n (logDensity f) v - log (normalizer f n) := by
    funext v
    rw [logDensity,density,raw,Real.log_div (exp_pos _).ne' hn.ne',log_exp]
  rw [logGradient,he,logGradient,← gradient_average hh n]
  funext v
  rw [gradient,gradient,fderiv_sub_const]

theorem flux (hd : Differentiable ℝ (logDensity f)) (hb : FluxBounds f G H)
    (hn : 0 < normalizer f n) :
    FluxBounds (density f n) (2*G) (derivativeMass * (5*H)) := by
  have he := score hd hb hn
  have hg := hb.gradient_nonneg
  have hh := hb.hessian_nonneg
  have hm := derivativeMass_nonneg
  refine ⟨by positivity,by positivity,?_,fun v => ?_,fun v => ?_⟩
  · rw [he]
    exact (average_smooth hb.diff.continuous n).differentiable (by simp)
  · rw [he]
    have hh := average_dist_le hb.diff.continuous n v 0 (2*G*bracket v)
    simp only [sub_zero] at hh
    refine hh fun y hy => (hb.gradient _).trans ?_
    rw [mul_comm 2 G,mul_assoc]
    exact mul_le_mul_of_nonneg_left (bracket_shift n v y hy) hg
  · rw [logHessian,he]
    exact hessian_estimate hb n v

end SmoothProfile

open SmoothProfile in
/-- Smooth densities approximating the density, its logarithmic gradient
and its logarithmic Hessian pointwise, with common Gaussian and flux bounds. -/
theorem smooth_profile_approximation (l L G H : ℝ) (hl : 0 < l) (hL : 0 < L) :
    ∃ l' > (0:ℝ), ∃ L' > (0:ℝ), ∃ G' H' : ℝ, ∀ f : Velocity → ℝ,
      GaussianProfile l L f → Continuous f → Differentiable ℝ (logDensity f) →
      FluxBounds f G H → ∃ g : ℕ → Velocity → ℝ,
        (∀ n, GaussianProfile l' L' (g n) ∧ ContDiff ℝ (1+1) (g n) ∧ FluxBounds (g n) G' H') ∧
        ∀ v, Tendsto (fun n => g n v) atTop (𝓝 (f v)) ∧
          Tendsto (fun n => logGradient (g n) v) atTop (𝓝 (logGradient f v)) ∧
          Tendsto (fun n => logHessian (g n) v) atTop (𝓝 (logHessian f v)) := by
  refine ⟨l * exp (-2*L) / 2,by positivity,2*L * exp l,by positivity,2*G,derivativeMass * (5*H),?_⟩
  intro f h hc hd hb
  have hm := normalizer_limit hl hL h hc
  obtain ⟨m,hm'⟩ := eventually_atTop.1 (hm.eventually (Icc_mem_nhds
    (by norm_num : (1/2:ℝ) < 1) (by norm_num : (1:ℝ) < 2)))
  have hn (n : ℕ) : normalizer f (n+m) ∈ Icc (1/2) 2 := hm' (n+m) (Nat.le_add_left _ _)
  have hp (n : ℕ) : 0 < normalizer f (n+m) := lt_of_lt_of_le (by norm_num) (hn n).1
  refine ⟨fun n => density f (n+m),fun n => ⟨profile hl hL h hc (hn n),?_,
    flux hd hb (hp n)⟩,fun v => ?_⟩
  · exact ((raw_smooth h hc (n+m)).div_const _).of_le (WithTop.coe_le_coe.mpr (le_top (a := (1 + 1 : ℕ∞))))
  · have hs : Tendsto (fun n : ℕ => n + m) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_add_right n m) tendsto_id
    refine ⟨?_,?_,?_⟩
    · simpa only [div_one, Function.comp_def, density] using
        ((raw_limit h hc v).div hm one_ne_zero).comp hs
    · simp only [score hd hb (hp _)]
      exact (average_limit hb.diff.continuous v).comp hs
    · simp only [logHessian,score hd hb (hp _)]
      exact (derivative_limit hb.diff v).comp hs

end FengWangKac
