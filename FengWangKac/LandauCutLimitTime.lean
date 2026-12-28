import FengWangKac.LandauCutLimitIntegral

/-! # Time continuity of the Coulomb operator at each fixed velocity -/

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

namespace Extraction
open Family
variable (Z : Extraction a B T f)

theorem bilinear_time (x p q : Velocity) : Continuous (fun t => landauBilinear (Z.u t) x p q) := by
  refine continuous_of_dominated (F := fun t w => ⟪p,coulomb (x-w) q⟫_ℝ * Z.u t w)
    (fun t => ((Z.bounded t).bilinear_int (Z.slice t) x p q).1)
    (fun t => (Z.bounded t).kernel x p q) ((envelope_int x).const_mul _) ?_
  exact ae_of_all _ fun w => continuous_const.mul
    (Z.continuous.comp (continuous_id.prodMk continuous_const))

theorem operator_time (x : Velocity) :
    ContinuousOn (fun t => operator (Z.u t) x) (Ioc 0 Z.τ) := by
  have h (i j : Fin 3) := (Z.spatial.tail [i,j]).time x
  refine ContinuousOn.add ?_ (continuousOn_const.mul ((Z.spatial.time x).pow 2))
  exact continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ =>
    (Z.bilinear_time x (basis i) (basis j)).continuousOn.mul (h i j)

theorem operator_integrable (ht : t ∈ Icc 0 Z.τ) (x : Velocity) :
    IntervalIntegrable (fun r => operator (Z.u r) x) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  have he : Ioc (0:ℝ) t ⊆ Ioc 0 Z.τ := Ioc_subset_Ioc le_rfl ht.2
  exact (integrable_const (Family.speed Z.K Z.C)).mono'
    (((Z.operator_time x).mono he).aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => Z.operator_bound (he hr) x)

end Extraction

end Cut

end Landau

end FengWangKac
