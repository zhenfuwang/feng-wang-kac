import FengWangKac.LandauCutCompact

/-! # Continuity, initial trace and moving-point convergence of the stopped limit -/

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

theorem initial : Z.u 0 = f := by
  funext x
  refine tendsto_nhds_unique_of_eventuallyEq (Z.values 0 x) (Z.family.begins x) ?_
  exact Eventually.of_forall fun n => congrFun
    (Z.family.frozen_eq (left_mem_Icc.mpr (Z.family.solves n).time.1.le)) x

theorem range (t : ℝ) (x : Velocity) : Z.u t x ∈ Icc 0 B := by
  refine isClosed_Icc.mem_of_tendsto (Z.values t x) ?_
  exact Eventually.of_forall fun n =>
    ((Z.family.solves n).data _ (Z.family.clock_mem n t)).range x

theorem tail (t : ℝ) (x : Velocity) : |Z.u t x| ≤ Z.K*weight 4 x :=
  le_of_tendsto (Z.values t x).abs (Eventually.of_forall fun n =>
    Z.uniform.decay n _ (Z.family.clock_mem n t) [] (by simp) x)

theorem continuous : Continuous (Function.uncurry Z.u) := by
  suffices LipschitzWith ⟨modulus Z.K Z.C,Z.uniform.modulus_pos.le⟩ (Function.uncurry Z.u) from
    this.continuous
  apply LipschitzWith.of_dist_le_mul
  rintro ⟨s,x⟩ ⟨t,y⟩
  rw [Real.dist_eq]
  exact le_of_tendsto ((Z.values s x).sub (Z.values t y)).abs
    (Eventually.of_forall fun n => Z.uniform.modulus_bound n s t x y)

theorem moving {s : ℕ → ℝ} {y : ℕ → Velocity} (hφ : Tendsto φ atTop atTop)
    (hs : Tendsto s atTop (𝓝 t)) (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun n => Z.family.frozen (φ n) (s n) (y n)) atTop (𝓝 (Z.u t x)) := by
  apply ((Z.values t x).comp hφ).congr_dist
  have hd := (tendsto_const_nhds (x := (t,x))).dist (hs.prodMk_nhds hy)
  have he := hd.const_mul (modulus Z.K Z.C)
  simp only [dist_self,mul_zero] at he
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) he
  rw [Real.dist_eq]
  exact Z.uniform.modulus_bound _ _ _ _ _

theorem clock_limit (ht : t ∈ Icc 0 Z.τ) :
    Tendsto (fun n => Z.family.clock n t) atTop (𝓝 t) := by
  simpa only [clock,max_eq_left ht.1,min_eq_right ht.2] using
    (Z.stop_limit.min (tendsto_const_nhds (x := max t 0)))

end Extraction

end Cut

end Landau

end FengWangKac
