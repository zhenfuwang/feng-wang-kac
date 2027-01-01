import FengWangKac.BoltzmannUniformScoreJoint
import FengWangKac.BoltzmannRelaxationOdd
import FengWangKac.BoltzmannTransverseVariance

/-! # A ball of partners transverse to any chosen direction -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace ScorePower
open Appendix.ClassicalUpgrade hiding sample
open Fisher Fisher.LocalCap Appendix.Regularized Appendix.Regularized.Transport
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x y z ξ ζ h : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i j k : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y H N Z G E Q p q θ c₀ A₀ R₀ L₀ : ℝ}
variable {J J' : Spin} {V W : Frame} {e e' σ : Direction}
variable {F : Spin → ℝ} {ψ : ℝ → ℝ} {P₀ : ℝ → Spin → ℝ}

theorem choose_center (x : Velocity) (e : Direction) :
    ∃ y : Velocity, ∀ w ∈ closedBall y 1, ‖w‖ ≤ 4 ∧
      ⟪(e : Velocity),x-w⟫_ℝ^2 + 4 ≤ ‖x-w‖^2 := by
  obtain ⟨h,hh,he⟩ := Relaxation.perpendicular (e:Velocity) (pole:Velocity)
  rw [unit_norm] at hh
  have hz : ∃ u : Velocity, ‖u‖ = 1 ∧ ⟪(e:Velocity),u⟫_ℝ = 0 ∧ ⟪x,u⟫_ℝ ≤ 0 := by
    rcases le_total ⟪x,h⟫_ℝ 0 with hx|hx
    · exact ⟨h,hh.symm,he,hx⟩
    exact ⟨-h,by rw [norm_neg,hh],by rw [inner_neg_right,he,neg_zero],
      by rw [inner_neg_right]; linarith⟩
  obtain ⟨u,hu,h₁,h₂⟩ := hz
  let y := (3:ℝ) • u
  have hy : ‖y‖ = 3 := by simp [y,norm_smul,hu]
  refine ⟨y,fun w hw => ?_⟩
  rw [mem_closedBall,dist_eq_norm] at hw
  refine ⟨by linarith [norm_sub_norm_le w y],?_⟩
  have hp := (le_abs_self _).trans (abs_real_inner_le_norm (y-w) u)
  rw [hu,mul_one,norm_sub_rev,inner_sub_left,show ⟪y,u⟫_ℝ = 3 by
    rw [show y = (3:ℝ) • u by rfl,real_inner_smul_left,real_inner_self_eq_norm_sq,hu]; ring] at hp
  let z := x-w
  let a := ⟪(e : Velocity),z⟫_ℝ
  have ha : 2 ≤ ‖z-a • (e:Velocity)‖ := by
    have hi := abs_real_inner_le_norm (z-a • (e:Velocity)) u
    rw [inner_sub_left,real_inner_smul_left,h₁,mul_zero,sub_zero,hu,mul_one] at hi
    refine le_trans ?_ ((neg_le_abs _).trans hi)
    rw [show z = x-w by rfl,inner_sub_left]
    linarith
  have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) ha 2
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm (e:Velocity) _,
    norm_smul,unit_norm,mul_one,Real.norm_eq_abs,sq_abs] at hb
  change a^2 + 4 ≤ ‖z‖^2
  unfold a at hb ⊢
  linarith

end ScorePower
end FengWangKac.Boltzmann.Continuation.Viscosity
