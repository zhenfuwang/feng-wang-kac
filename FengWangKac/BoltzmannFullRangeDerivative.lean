import FengWangKac.BoltzmannFullRangeThermal
import FengWangKac.BoltzmannHSUgLayer

/-! # Decay of time derivatives from a uniform Taylor estimate -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial.Smoothing
namespace FullRange
open Viscosity.ApproximationHeight
open Appendix Appendix.ClassicalUpgrade Appendix.ClassicalUpgrade.HigherOrder
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
open Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

variable {u' w₁ w₂ : ℝ → Velocity → ℝ} {f₁ f₂ g₁ g₂ : Velocity → ℝ}
variable {L₁ L₂ M₁ M₂ : ℝ} {I : Set ℝ}
variable {φ : ℕ → ℕ} {S : Viscosity.Scheme b γ f}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {κ Λ : ℝ} {E J₀ : Set ℝ}

theorem small_step (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ r > (0:ℝ), M*r ≤ ε/4 := by
  have hp : 0 < M+1 := by linarith
  refine ⟨ε/4/(M+1),by positivity,?_⟩
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one : M ≤ M+1)
    (by positivity : 0 ≤ ε/4/(M+1))).trans_eq (mul_div_cancel₀ _ hp.ne')

theorem slope_bound {X Y Z V : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hm : M*r ≤ ε/4) (hx : |X-Z| ≤ r*ε/4) (hy : |Y-Z| ≤ r*ε/4)
    (hv : |X-Y-r*V| ≤ M*r^2) : |V| < ε := by
  apply (mul_lt_mul_iff_right₀ hr).mp
  rw [show r * |V| = |r*V| by rw [abs_mul,abs_of_pos hr]]
  have hh := abs_sub_le X Z Y
  rw [abs_sub_comm Z Y] at hh
  have hi : |r*V| ≤ |X-Y|+|X-Y-r*V| := by
    simpa only [sub_zero,abs_sub_comm,add_comm] using abs_sub_le (r*V) (X-Y) 0
  linarith only [hi,hh,hv,hx,hy,mul_le_mul_of_nonneg_right hm hr.le,mul_pos hr hε]

theorem Approaches.derivative (hs : Approaches u f)
    (he : Evolves (Ioi T) u u') (hu : Stable (Ioi T) u') :
    Approaches u' 0 := by
  obtain ⟨M,hM,hm⟩ := he.taylor (convex_Ioi _) hu.variation 0 0
  have hg : Uniform (Ici (T+1)) u' :=
    (hu.restrict (Ici_subset_Ioi.mpr (lt_add_one T)) (u' := u') (fun _ _ => rfl)).estimates
  refine upgrade hg (Metric.tendstoUniformly_iff.mpr fun ε hε => ?_)
  obtain ⟨r,hr,h⟩ := small_step hM hε
  obtain ⟨A,hA⟩ := eventually_atTop.mp (hs 0 0 (r*ε/4) (by positivity))
  filter_upwards [eventually_gt_atTop T,eventually_ge_atTop A] with t ht ht' v
  have hv := (hm t ht (t+r) (by exact lt_trans ht (lt_add_of_pos_right _ hr))).size.bound v
  simp only [remainder,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,add_sub_cancel_left,
    abs_of_pos hr] at hv
  rw [dist_comm,Real.dist_eq,Pi.zero_apply,sub_zero]
  exact slope_bound hr hε h ((hA _ (by linarith : A ≤ t+r)).size.bound v)
    ((hA t ht').size.bound v) hv

end FullRange
end FengWangKac.Boltzmann.Continuation.Partial.Smoothing
