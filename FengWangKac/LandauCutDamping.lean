import FengWangKac.LandauCutFlow
import FengWangKac.LandauPieceTrajectory

/-! # Recover the regularized form using a damped Coulomb density -/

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

def damping (ε : ℝ) (z : Velocity) := ‖z‖^3 * scalar ε z

def damp (ε : ℝ) (f : Velocity → ℝ) (x w : Velocity) := damping ε (x-w) * f w

theorem damping_range (he : 0 < ε) (z : Velocity) : damping ε z ∈ Icc 0 1 := by
  rw [damping,scalar,← div_eq_mul_inv]
  have hp := radius_pos he z
  exact ⟨by positivity,div_le_one_of_le₀
    (pow_le_pow_left₀ (norm_nonneg _) (radius_le ε z) 3) (by positivity)⟩

theorem damp_continuous (he : 0 < ε) (hf : Continuous f) (x : Velocity) :
    Continuous (damp ε f x) :=
  (((continuous_const.sub continuous_id).norm.pow 3).mul
    ((scalar_smooth he).continuous.comp (continuous_const.sub continuous_id))).mul hf

theorem kernel_eq (ε : ℝ) (p q z : Velocity) :
    kernel ε p q z = ⟪p,coulomb z q⟫_ℝ * damping ε z := by
  by_cases hz : z = 0
  · simp [hz,kernel]
  have h := norm_ne_zero_iff.mpr hz
  rw [kernel,damping,cross_inner,real_inner_self_eq_norm_sq,coulomb,real_inner_smul_right,
    inner_sub_right,real_inner_smul_right]
  field_simp

theorem bilinear_eq (ε : ℝ) (f : Velocity → ℝ) (x p q : Velocity) :
    bilinear ε f x p q = landauBilinear (damp ε f x) x p q := by
  simp only [bilinear,kernel_eq,landauBilinear,damp,mul_assoc]

theorem contraction_eq (ε : ℝ) (f g : Velocity → ℝ) (x : Velocity) :
    contraction ε f g x = landauContraction (damp ε f x) g x := by
  simp only [contraction,bilinear_eq,landauContraction,cons,nil]

theorem compact (hf : Supported f R) : HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Velocity) R) ?_
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h => hx (hf x h)

theorem bilinear_int (he : 0 < ε) (hs : Supported f R) (hf : Continuous f)
    (x p q : Velocity) : Integrable (fun w => kernel ε p q (x-w) * f w) := by
  refine (((kernel_smooth he p q).continuous.comp (continuous_const.sub continuous_id)).mul
    hf).integrable_of_hasCompactSupport ?_
  exact compact (R := R) fun w hw => by simp [hs w hw]

end Cut

end Landau

end FengWangKac
