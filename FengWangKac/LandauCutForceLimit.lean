import FengWangKac.LandauCutForce
import FengWangKac.LandauCutOrderBound

/-! # Passing through the Coulomb singularity and the quasilinear contraction -/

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

theorem bilinear_limit (t : ℝ) (x p q : Velocity) :
    Tendsto (fun n => bilinear (SmoothProfile.radius (Z.family.index n))
      (Z.family.frozen n t) x p q) atTop (𝓝 (landauBilinear (Z.u t) x p q)) := by
  unfold bilinear landauBilinear
  refine tendsto_integral_of_dominated_convergence (fun w => ‖p‖*‖q‖*Z.K*envelope x w)
    ?_ ((envelope_int x).const_mul _) ?_ ?_
  · intro n
    have h := (Z.family.solves n).data _ (Z.family.clock_mem n t)
    exact (bilinear_int (Z.family.solves n).core h.support h.smooth.continuous x p q).1
  · intro n
    simpa only [kernel_eq,mul_assoc,damp] using (Z.uniform.damped n t x).kernel x p q
  · exact ae_of_all _ fun w =>
      ((kernel_limit p q (x-w)).comp Z.family.core_limit).mul (Z.values t w)

theorem contraction_limit (ht : t ∈ Ioc 0 Z.τ) (x : Velocity) :
    Tendsto (fun n => contraction (SmoothProfile.radius (Z.family.index n))
      (Z.family.frozen n t) (Z.family.frozen n t) x)
      atTop (𝓝 (landauContraction (Z.u t) (Z.u t) x)) := by
  unfold contraction landauContraction
  exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
    (Z.bilinear_limit t x (basis i) (basis j)).mul (Z.word_limit ht [i,j] x)

theorem force_limit (ht : t ∈ Ioc 0 Z.τ) (x : Velocity) :
    Tendsto (fun n => Z.family.force n t x) atTop (𝓝 (operator (Z.u t) x)) := by
  refine ((Z.contraction_limit ht x).add (((Z.values t x).pow 2).const_mul (8*π))).congr' ?_
  filter_upwards [Z.family.grows.eventually (eventually_ge_atTop ‖x‖)] with n hn
  rw [Family.force,rhs,bernsteinCutoff_one (extent_pos _) hn,one_pow,one_mul]

end Extraction

end Cut

end Landau

end FengWangKac
