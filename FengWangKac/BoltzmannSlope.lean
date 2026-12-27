import FengWangKac.BoltzmannL2
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Differentiating an L² curve by dominated pointwise difference quotients -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

open scoped ENNReal
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

variable {X Y : ℝ → Space μ} {x y u v : Space μ} {t d : ℝ}

theorem slope_ae {Φ : ℝ → α → ℝ} {D : α → ℝ} {s : ℝ}
    (hs : ⇑(X s) =ᵐ[μ] Φ s) (ht : ⇑(X t) =ᵐ[μ] Φ t) (hd : ⇑v =ᵐ[μ] D) :
    ⇑(slope X t s - v) =ᵐ[μ] fun a => slope (fun r => Φ r a) t s - D a := by
  simp only [slope_def_module]
  filter_upwards [Lp.coeFn_sub ((s-t)⁻¹ • (X s-X t)) v,Lp.coeFn_smul (s-t)⁻¹ (X s-X t),
    Lp.coeFn_sub (X s) (X t),hs,ht,hd] with a ha hb hc he hf hg
  simp only [ha,Pi.sub_apply,hb,Pi.smul_apply,hc,he,hf,hg]

theorem derivative_L2 {Φ : ℝ → α → ℝ} {D B : α → ℝ}
    (hx : ∀ᶠ s in 𝓝 t, ⇑(X s) =ᵐ[μ] Φ s) (hv : ⇑v =ᵐ[μ] D)
    (hd : ∀ᵐ a ∂μ, HasDerivAt (fun s => Φ s a) (D a) t)
    (hb : ∀ᶠ s in 𝓝[≠] t, ∀ᵐ a ∂μ, |slope (fun r => Φ r a) t s| ≤ B a)
    (hi : MemLp B 2 μ) : HasDerivAt X v t := by
  let H s a := (slope (fun r => Φ r a) t s - D a)^2
  let M (a) := 2 * (B a ^ 2 + D a ^ 2)
  have hm : Integrable M μ :=
    (hi.integrable_sq.add'' ((Lp.memLp v).ae_eq hv).integrable_sq).const_mul 2
  have he : ∀ᶠ s in 𝓝[≠] t, (fun a => (slope X t s - v) a ^ 2) =ᵐ[μ] H s := by
    filter_upwards [hx.filter_mono nhdsWithin_le_nhds] with s hs
    exact (slope_ae hs hx.self_of_nhds hv).mono fun a ha => congrArg (· ^ 2) ha
  have hl : Tendsto (fun s => ∫ a, H s a ∂μ) (𝓝[≠] t) (𝓝 (∫ _ : α, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence M ?_ ?_ hm ?_
    · filter_upwards [he] with s hs
      exact ((Lp.memLp (slope X t s - v)).integrable_sq.congr hs).1
    · filter_upwards [hb] with s hs
      filter_upwards [hs] with a ha
      unfold H M
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hp := pow_le_pow_left₀ (abs_nonneg _) ha 2
      rw [sq_abs] at hp
      nlinarith only [hp,sq_nonneg (slope (fun r => Φ r a) t s + D a)]
    filter_upwards [hd] with a ha
    simpa only [H,sub_self,zero_pow (by decide : 2 ≠ 0)] using
      (((hasDerivAt_iff_tendsto_slope.mp ha).sub_const (D a)).pow 2)
  rw [integral_zero] at hl
  have hq : Tendsto (fun s => ‖slope X t s - v‖^2) (𝓝[≠] t) (𝓝 0) := by
    refine hl.congr' ?_
    filter_upwards [he] with s hs
    rw [norm_square]
    exact integral_congr_ae hs.symm
  rw [hasDerivAt_iff_tendsto_slope,tendsto_iff_norm_sub_tendsto_zero]
  simpa only [sqrt_sq (norm_nonneg _),sqrt_zero] using hq.sqrt

end FengWangKac.Boltzmann
