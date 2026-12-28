import FengWangKac.LandauBootstrapIncrement

/-! # The full Fréchet derivative of a time-dependent velocity profile -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Bootstrap

open Cut
variable {U : Set ℝ} {F : ℝ → Velocity → ℝ}

open ContinuousLinearMap

def differential (u b : ℝ → Velocity → ℝ) (z : ℝ × Velocity) :
    (ℝ × Velocity) →L[ℝ] ℝ :=
  b z.1 z.2 • fst ℝ ℝ Velocity + ∑ i : Fin 3,
    partialD [i] (u z.1) z.2 • (EuclideanSpace.proj (𝕜 := ℝ) i).comp (snd ℝ ℝ Velocity)

theorem differential_apply (u b : ℝ → Velocity → ℝ) (t : ℝ) (x : Velocity) (w : ℝ × Velocity) :
    differential u b (t,x) w = w.1*b t x + fderiv ℝ (u t) x w.2 := by
  rw [differential,add_apply,smul_apply,ContinuousLinearMap.sum_apply,Sharp.Common.expansion]
  exact congrArg₂ (· + ·) (mul_comm _ _) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem Rate.derivative (h : Rate U u b) (ho : IsOpen U) (hu : Spatial U u)
    (hb : Spatial U b) (ht : t ∈ U) (x : Velocity) :
    HasFDerivAt (Function.uncurry u) (differential u b (t,x)) (t,x) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  have hi := (hu.regular t ht).differentiable (by simp) x
  have hs := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hi.hasFDerivAt).bound (half_pos hε)
  have he : Tendsto Prod.snd (𝓝 (0:ℝ × Velocity)) (𝓝 (0:Velocity)) := continuous_snd.tendsto _
  filter_upwards [h.increment ho hb ht x (half_pos hε),he.eventually hs] with w hw hw'
  change ‖u (t+w.1) (x+w.2) - u t x - differential u b (t,x) w‖ ≤ _
  rw [differential_apply,show u (t+w.1) (x+w.2) - u t x - (w.1*b t x + fderiv ℝ (u t) x w.2) =
    (u (t+w.1) (x+w.2) - u t (x+w.2) - w.1*b t x) +
    (u t (x+w.2) - u t x - fderiv ℝ (u t) x w.2) by ring]
  refine (norm_add_le _ _).trans ((add_le_add hw hw').trans ?_)
  have h' : ‖w.2‖ ≤ ‖w‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  linarith only [mul_le_mul_of_nonneg_left h' hε.le]

end Bootstrap

end Landau

end FengWangKac
