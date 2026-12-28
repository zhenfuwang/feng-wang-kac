import FengWangKac.LandauCutForceLimit

/-! # The exact time integral equation for the limiting Coulomb flow -/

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

theorem operator_bound (ht : t ∈ Ioc 0 Z.τ) (x : Velocity) :
    ‖operator (Z.u t) x‖ ≤ Family.speed Z.K Z.C :=
  le_of_tendsto (Z.force_limit ht x).norm (Eventually.of_forall fun n =>
    Z.uniform.force_bound n t x)

theorem integral (ht : t ∈ Ioo 0 Z.τ) (x : Velocity) :
    Z.u t x = f x + ∫ r in (0:ℝ)..t, operator (Z.u r) x := by
  have hi : Tendsto (fun n => ∫ r in (0:ℝ)..t, Z.family.force n r x) atTop
      (𝓝 (∫ r in (0:ℝ)..t, operator (Z.u r) x)) := by
    simp only [intervalIntegral.integral_of_le ht.1.le]
    refine tendsto_integral_of_dominated_convergence (fun _ => Family.speed Z.K Z.C)
      (fun n => (Z.family.force_continuous n x).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun r => Z.uniform.force_bound n r x) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact Z.force_limit ⟨hr.1,hr.2.trans ht.2.le⟩ x
  refine tendsto_nhds_unique_of_eventuallyEq (Z.values t x) ((Z.family.begins x).add hi) ?_
  filter_upwards [Z.stop_limit.eventually (le_mem_nhds ht.2)] with n hn
  exact Z.family.integral ⟨ht.1.le,hn⟩ x

end Extraction

end Cut

end Landau

end FengWangKac
