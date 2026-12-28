import FengWangKac.LandauCutSpatialRhs

/-! # Differentiation of a time primitive using only local spatial bounds -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Cut

open Walk
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {ι : Type*} [Fintype ι]

def primitive (u : ℝ → Velocity → ℝ) (s t : ℝ) (x : Velocity) :=
  ∫ r in Ioc s t, u r x

theorem Spatial.derivative {U : Set ℝ} (h : Spatial U u) :
    ContinuousOn (fun z : ℝ × Velocity => fderiv ℝ (u z.1) z.2) (U ×ˢ univ) := by
  have he : (fun z : ℝ × Velocity => fderiv ℝ (u z.1) z.2) =
      fun z => ∑ i, partialD [i] (u z.1) z.2 • EuclideanSpace.proj (𝕜 := ℝ) i := by
    funext z
    ext w
    rw [Sharp.Common.expansion,ContinuousLinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [he]
  exact continuousOn_finset_sum _ fun i _ => (h.joint [i]).smul continuousOn_const

theorem Spatial.primitive_derivative (h : Spatial (Icc s t) u) (x : Velocity) :
    IntegrableOn (fun r => fderiv ℝ (u r) x) (Ioc s t) ∧
    HasFDerivAt (primitive u s t) (∫ r in Ioc s t, fderiv ℝ (u r) x) x := by
  have hc : ContinuousOn (fun r => fderiv ℝ (u r) x) (Icc s t) :=
    h.derivative.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hr => ⟨hr,mem_univ _⟩)
  have hi : IntegrableOn (fun r => fderiv ℝ (u r) x) (Ioc s t) :=
    (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hu (y) : IntegrableOn (fun r => u r y) (Ioc s t) :=
    ((h.time y).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod (isCompact_closedBall x 1)).exists_bound_of_continuousOn
    (h.derivative.mono (prod_mono_right (subset_univ _)))
  refine ⟨hi,hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y r => u r y) (F' := fun y r => fderiv ℝ (u r) y) zero_lt_one
    (Eventually.of_forall fun y => (hu y).1) (hu x) hi.1 ?_ (integrable_const B) ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr y hy
    exact hB (r,y) ⟨Ioc_subset_Icc_self hr,ball_subset_closedBall hy⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr y _
  exact ((h.regular r (Ioc_subset_Icc_self hr)).differentiable (by simp) y).hasFDerivAt

end Cut

end Landau

end FengWangKac
