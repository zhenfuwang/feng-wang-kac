import FengWangKac.LandauCutFloor
import FengWangKac.BoltzmannRelaxationOdd
import FengWangKac.LandauDerivativeAnisotropicKernel

/-! # A transverse ball of partners for every velocity and test direction -/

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

theorem transverse_center (x p : Velocity) :
    ∃ y : Velocity, ‖y‖ = 1/2 ∧ ‖p‖/2 ≤ ‖cross (x-y) p‖ := by
  obtain ⟨z,hz,ho⟩ := Boltzmann.Relaxation.perpendicular p ((1/2:ℝ) • basis 0)
  rw [norm_smul,norm_basis,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (1/2:ℝ)),mul_one] at hz
  have he : ‖cross z p‖ = ‖p‖/2 := by
    have hh := cross_norm_sq z p
    rw [← hz,real_inner_comm p z,ho] at hh
    nlinarith [norm_nonneg (cross z p),norm_nonneg p]
  rcases le_or_gt (‖p‖/2) ‖cross (x-z) p‖ with h|h
  · exact ⟨z,hz.symm,h⟩
  refine ⟨-z,by rwa [norm_neg,eq_comm],?_⟩
  have ha : cross (x - -z) p - cross (x - z) p = (2:ℝ) • cross z p := by
    rw [← LinearMap.sub_apply,← map_sub,sub_neg_eq_add,show x+z-(x-z) = (2:ℝ) • z by
      rw [two_smul];abel,map_smul]
    rfl
  have hu := norm_sub_le (cross (x - -z) p) (cross (x-z) p)
  rw [ha,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (2:ℝ)),he] at hu
  linarith

theorem transverse_ball (x p : Velocity) :
    ∃ y : Velocity, ∀ w ∈ closedBall y (1/4), ‖w‖ ≤ 1 ∧ ‖p‖/4 ≤ ‖cross (x-w) p‖ := by
  obtain ⟨y,hy,hc⟩ := transverse_center x p
  refine ⟨y,?_⟩
  intro w hw
  rw [mem_closedBall,dist_eq_norm] at hw
  have he : cross (x-y) p = cross (x-w) p + cross (w-y) p := by
    rw [← LinearMap.add_apply,← map_add,sub_add_sub_cancel]
  have h := (cross_le_product (w-y) p).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg p))
  rw [he] at hc
  constructor
  · linarith [norm_sub_norm_le w y]
  linarith [norm_add_le (cross (x-w) p) (cross (w-y) p)]

end Cut

end Landau

end FengWangKac
