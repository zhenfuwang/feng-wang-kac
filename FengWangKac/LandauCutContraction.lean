import FengWangKac.LandauCutMatrix

/-! # The exact nondivergence form of the stopped walk limit -/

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

theorem test_mean (he : 0 < ε) (hr : 0 < R) (hf : ContDiff ℝ ∞ f)
    (x : Velocity) (k : Fin 3) :
    mean (model he hr).law (test (jumpField ε R k) f) x =
      ∑ i, ∑ j, (∫ w, term ε R f x i j k w ∂(model he hr).law.measure) * partialD [i,j] f x := by
  unfold mean
  simp_rw [test_form hf]
  let μ := (model he hr).law.measure
  let F := fun i j w => term ε R f x i j k w * partialD [j,i] f x
  have hi (i j) : Integrable (F i j) μ := (term_int he hr hf x i j k).mul_const _
  change (∫ w, ∑ i, ∑ j, F i j w ∂μ) = _
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : partialD [j,i] f x = partialD [i,j] f x := D_comm hf.contDiffAt _ _
  unfold F
  rw [h,integral_mul_const]

theorem diffusion_eq (he : 0 < ε) (hr : 0 < R) (hf : ContDiff ℝ ∞ f)
    (hs : Supported f (2*R)) (x : Velocity) :
    diffusion (model he hr) f x = bernsteinCutoff R x^2 * contraction ε f f x := by
  change (3:ℝ)⁻¹ * (∑ k, mean (model he hr).law (test (jumpField ε R k) f) x) = _
  simp_rw [test_mean he hr hf]
  rw [Finset.sum_comm,contraction,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul,covariance he hr hf hs]
  ring

theorem generator_eq (he : 0 < ε) (hr : 0 < R) (hf : ContDiff ℝ ∞ f)
    (hs : Supported f (2*R)) (x : Velocity) :
    generator (model he hr) f x = rhs ε R f x := by
  rw [generator,diffusion_eq he hr hf hs,rhs,reaction]
  change _ + 8*π*bernsteinCutoff R x^2*(f x*f x) = _
  ring

end Cut

end Landau

end FengWangKac
