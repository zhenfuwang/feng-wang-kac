import FengWangKac.LandauCutLimitDecay

/-! # Joint continuity of every limiting spatial jet away from time zero -/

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

theorem spatial : Spatial (Ioc 0 Z.τ) Z.u := by
  refine ⟨fun _ ht => Z.regular ht,fun I => joint_of_controlled Z.continuous.continuousOn ?_ I⟩
  intro s hs t ht he
  refine ⟨fun n => Z.regular (hs n),?_⟩
  intro k _
  obtain ⟨K,hK,hk⟩ := Z.smooth_decay k (by decide : 3 ≤ 3) (half_pos ht.1)
  refine ⟨K,hK,?_⟩
  filter_upwards [he.eventually (le_mem_nhds (half_lt_self ht.1))] with n hn
  intro J hj y _
  exact (hk _ ⟨hn,(hs n).2⟩ J hj y).trans (mul_le_of_le_one_right hK.le (weight_one _ _))

theorem bounded (t : ℝ) : Bounded (Z.u t) Z.K := fun x =>
  (Z.tail t x).trans (mul_le_mul_of_nonneg_left (weight_anti (by decide : 2 ≤ 4) x)
    Z.uniform.size.le)

theorem slice (t : ℝ) : Continuous (Z.u t) :=
  Z.continuous.comp (continuous_const.prodMk continuous_id)

theorem coeff (t : ℝ) (x : Velocity) : HasLandauCoefficient (Z.u t) x :=
  (Z.bounded t).coefficient (Z.slice t) x

end Extraction

end Cut

end Landau

end FengWangKac
