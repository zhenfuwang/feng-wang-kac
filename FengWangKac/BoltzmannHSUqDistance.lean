import FengWangKac.BoltzmannHSUqRepresentative

/-! # From small L¹ distance to uniform approximation -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Partial.Smoothing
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
open Third
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

variable {u' w₁ w₂ : ℝ → Velocity → ℝ} {f₁ f₂ g₁ g₂ : Velocity → ℝ}
variable {L₁ L₂ M₁ M₂ : ℝ} {I : Set ℝ}
variable {φ : ℕ → ℕ} {S : Viscosity.Scheme b γ f}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
theorem shape_sub (hf : Shape k d M f) (hg : Shape k d L g) :
    Shape k d (M+L) (f-g) := by
  intro xs hw hn v
  rw [branch_minus,Pi.sub_apply,add_mul,add_mul]
  exact (abs_sub _ _).trans (add_le_add (hf hw hn v) (hg hw hn v))

theorem uniform_of_distance (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ ⦃f g⦄, Shape 4 2 M (f-g) → velocityL1 f g ≤ δ →
      ∀ v, |f v-g v| ≤ ε := by
  let r := min (1:ℝ) (ε/(2*(M+1)))
  have hr : 0 < r := by unfold r; positivity
  have hp : 0 < (volume (Metric.ball (0:Velocity) r)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos _ _ hr).ne' measure_ball_lt_top.ne
  refine ⟨(volume (Metric.ball (0:Velocity) r)).toReal * (ε/4),by positivity,?_⟩
  intro f g h hd v
  by_contra! hv
  have hi : Integrable (fun x => |f x - g x|) := (h.second.integrable (by decide)).abs
  have hl (x : Velocity) (hx : x ∈ Metric.ball v r) : ε/2 ≤ |f x-g x| := by
    unfold r at hx
    rw [Metric.mem_ball,lt_min_iff,lt_div_iff₀ (by positivity)] at hx
    have he := local_difference h hx.1.le
    rw [Real.dist_eq,Pi.sub_apply,Pi.sub_apply] at he
    have hh := abs_sub_le (f v-g v) (f x-g x) 0
    rw [sub_zero,sub_zero,abs_sub_comm (f v-g v) (f x-g x)] at hh
    linarith only [he,hx.2,hv,dist_nonneg (x := x) (y := v),hh]
  have ha := (setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
    hi.integrableOn measurableSet_ball hl).trans ((setIntegral_le_integral hi
      (Eventually.of_forall fun _ => abs_nonneg _)).trans hd)
  rw [setIntegral_const,smul_eq_mul,Measure.real_def,Measure.addHaar_ball_center] at ha
  exact ha.not_gt (mul_lt_mul_of_pos_left (by linarith) hp)

end Continuation.Partial.Smoothing
end FengWangKac.Boltzmann
