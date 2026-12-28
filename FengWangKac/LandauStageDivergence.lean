import FengWangKac.LandauStageFlux
import FengWangKac.FisherMonotonicity

/-! # Divergence form and time regularity on the observed interval -/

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
variable (W : Run Z S)

theorem divergence (ht : t ∈ Ioc 0 S) : LandauFluxEquationAt W.u t := by
  obtain ⟨d,hd,L,hL,G,H,hb⟩ := W.bounds
  obtain ⟨hp,hf,hg⟩ := hb t (Ioc_subset_Icc_self ht)
  have hc : LogCurvature (W.u t) H := ⟨hf.hessian_nonneg,hf.diff,hf.hessian⟩
  obtain ⟨_,_,hw,_,hB,hD⟩ := hc.gaussian_derivative (hp.fluxWeight hd hL) hg hp.pos
  intro v
  change HasDerivAt (fun r => W.u r v) (velocityDivergence (landauMassFlux (W.u t)) v) t
  rw [hc.massFlux_divergence hw (W.flow.space t ht.1) hp.pos hB hD v (W.σ t v)
    (W.flow.factor t ht.1 v),← W.flow.equation t ht.1 ht.2 v]
  exact (W.flow.time t ht.1 v).hasDerivAt

theorem time_continuous (v : Velocity) : ContinuousOn (fun t => W.u t v) (Ici 0) :=
  W.flow.continuous.comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ ht => ⟨ht,mem_univ _⟩

open FisherVariation

theorem continuous_divergence :
    ContinuousOn (fun z : ℝ × Velocity => velocityDivergence (logGradient (W.u z.1)) z.2)
      (Ioi 0 ×ˢ univ) := by
  have hc := smooth_score W.flow.smooth (fun t ht => W.flow.pos t ht.le)
  unfold velocityDivergence
  refine continuousOn_finset_sum _ fun k _ => ?_
  let P := EuclideanSpace.proj (𝕜 := ℝ) k
  have hd : ContDiffOn ℝ ∞ (fun z : ℝ × Velocity => logGradient (W.u z.1) z.2 k)
      (Ioi 0 ×ˢ univ) := P.contDiff.comp_contDiffOn hc
  exact P.continuous.comp_continuousOn (Bernstein.smooth_joint_gradient hd).continuousOn

theorem continuous_test (v : Velocity) :
    ContinuousOn (fun r => test (W.u r) (W.u t) v) (Ioi 0) := by
  have hv : ContinuousOn (fun r : ℝ => (r,v)) (Ioi 0) :=
    (continuous_id.prodMk continuous_const).continuousOn
  have he : MapsTo (fun r : ℝ => (r,v)) (Ioi 0) (Ioi 0 ×ˢ univ) :=
    fun _ hr => ⟨hr,mem_univ _⟩
  have hs := smooth_score W.flow.smooth (fun r hr => W.flow.pos r hr.le)
  exact (((continuous_divergence W).comp hv he).add continuousOn_const |>.add
    ((hs.continuousOn.comp hv he).inner (𝕜 := ℝ) continuousOn_const)).neg

end Run

end Stage

end Landau

end FengWangKac
