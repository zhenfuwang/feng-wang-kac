import FengWangKac.LandauStageSlope

/-! # First variation of the Fisher information before the threshold -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V S : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {σ₀ : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Stage
open Cut
variable {Z : Extraction a B T f}

namespace Run
open FisherVariation
variable (W : Run Z S)

theorem fisher_derivative (ht : t ∈ Ioo 0 S) :
    HasDerivAt (fun s => ∫ v, ‖logGradient (W.u s) v‖ ^ 2 * W.u s v)
      (∫ v, (-2 * velocityDivergence (logGradient (W.u t)) v - ‖logGradient (W.u t) v‖ ^ 2) *
        velocityDivergence (landauMassFlux (W.u t)) v) t := by
  obtain ⟨l,hl,L,hL,G,H,hb⟩ := W.bounds
  obtain ⟨hp,hf,hd⟩ := hb t (Ioo_subset_Icc_self ht)
  let I := fun r => ∫ v, ‖logGradient (W.u r) v‖ ^ 2 * W.u r v
  let Q := fun (s : ℝ) (v : Velocity) => test (W.u s) (W.u t) v * slope (fun r => W.u r v) t s
  let D := fun v => test (W.u t) (W.u t) v * velocityDivergence (landauMassFlux (W.u t)) v
  have hq (s : ℝ) (hs : s ∈ Ioo 0 S) :
      Integrable (Q s) ∧ (∫ v, Q s v) = slope I t s := by
    obtain ⟨hp',hf',hd'⟩ := hb s (Ioo_subset_Icc_self hs)
    obtain ⟨hi,he⟩ := difference (hp'.fluxWeight hl hL) (hp.fluxWeight hl hL)
      hd' hd hp'.pos hp.pos hf' hf
    have heq : Q s = fun v => (test (W.u s) (W.u t) v * (W.u s v - W.u t v)) / (s-t) := by
      funext v
      unfold Q
      rw [slope_def_field,← mul_div_assoc]
    rw [heq,integral_div,he,slope_def_field]
    exact ⟨hi.div_const _,rfl⟩
  have hs : ∀ᶠ s in 𝓝[≠] t, s ∈ Ioo 0 S := nhdsWithin_le_nhds (Ioo_mem_nhds ht.1 ht.2)
  have hlm : Tendsto (fun s => ∫ v, Q s v) (𝓝[≠] t) (𝓝 (∫ v, D v)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (entropyEnvelope (6*H + G^2) (FisherVariation.scale l L G H) (2*(l/3)))
      (hs.mono fun s h₁ => (hq s h₁).1.aestronglyMeasurable) ?_
      (integrable_entropyEnvelope (hp.fluxWeight hl hL).pos _ _) ?_
    · filter_upwards [hs,self_mem_nhdsWithin] with s h₁ h₂
      exact ae_of_all _ (W.slope_bound ht hl hL hb h₁ h₂)
    · filter_upwards with v
      have hc := (continuous_test (t := t) W v).continuousAt (Ioi_mem_nhds ht.1)
      have he : HasDerivAt (fun s => W.u s v)
          (velocityDivergence (landauMassFlux (W.u t)) v) t := W.divergence (Ioo_subset_Ioc_self ht) v
      exact hc.continuousWithinAt.tendsto.mul (hasDerivAt_iff_tendsto_slope.mp he)
  simp_rw [← test_self]
  exact hasDerivAt_iff_tendsto_slope.mpr
    (hlm.congr' (hs.mono fun s h₁ => (hq s h₁).2))

end Run

end Stage

end Landau

end FengWangKac
