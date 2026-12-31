import FengWangKac.BoltzmannHSUgDirectional

/-! # Recovering a linear velocity differential from all directional limits -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder.Spacetime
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
variable {a₀ : Velocity → ℝ}

def Limit (f : Velocity → ℝ) (v : Velocity) (a₀ : Velocity → ℝ) : Prop :=
  ∀ x, Tendsto (fun n => diff x (ratio n) f v) atTop (𝓝 (a₀ x))

theorem Limit.bounded (h : Limit f v a₀) (hf : Shape k 2 M f) (x : Velocity) :
    |a₀ x| ≤ M * ‖x‖ := by
  refine le_of_tendsto (h x).abs ?_
  filter_upwards [eventually_step x] with n hn
  have hp := (ratio_mem n).1
  rw [diff,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact ((hf.step (short hp hn)).size.bound v).trans_eq
    (by rw [norm_smul,Real.norm_of_nonneg hp.le]; ring)

theorem Limit.plus (h : Limit f v a₀) (hf : Shape k 2 M f) (x y : Velocity) :
    a₀ (x+y) = a₀ x + a₀ y := by
  have hi := ((h (x+y)).sub ((h x).add (h y))).abs
  have ht := ratio_tendsto.const_mul (M*‖x‖*‖y‖)
  rw [mul_zero] at ht
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  refine le_antisymm (le_of_tendsto_of_tendsto hi ht ?_) (abs_nonneg _)
  filter_upwards [eventually_step x,eventually_step y] with n hn hn'
  convert hf.small (ratio_mem n).1 hn hn' v using 1
  simp only [diff,inc,smul_add,add_assoc,add_comm (ratio n • x) (ratio n • y)]
  ring_nf

theorem differential (hf : Shape k 2 M f) (v : Velocity) :
    ∃ A : Velocity →L[ℝ] ℝ, Limit f v A := by
  choose a₀ ha using hf.limit v
  have hl : Limit f v a₀ := ha
  let a' : Velocity →+ ℝ := {
    toFun := a₀
    map_zero' := by simpa using hl.bounded hf 0
    map_add' := hl.plus hf }
  have hc : Continuous a' := by
    apply continuous_iff_continuousAt.mpr
    intro x
    refine Metric.continuousAt_iff.mpr fun ε hε => ?_
    have hm := hf.nonneg
    have hp : 0 < M+1 := by positivity
    refine ⟨ε/(M+1),by positivity,fun y hy => ?_⟩
    rw [dist_eq_norm,lt_div_iff₀ hp] at hy
    rw [Real.dist_eq,← map_sub]
    exact (hl.bounded hf (y-x)).trans_lt (by linarith [norm_nonneg (y-x)])
  exact ⟨a'.toRealLinearMap hc,hl⟩

end Appendix.ClassicalUpgrade.HigherOrder.Spacetime
end FengWangKac.Boltzmann
