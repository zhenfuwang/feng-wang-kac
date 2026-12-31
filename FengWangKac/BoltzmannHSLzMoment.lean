import FengWangKac.BoltzmannHSLzCap

/-! # Moments of the polar coordinate by rotating two meridian planes -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


def height (e : Direction) : ℝ := 1 + ⟪(e:Velocity),(pole:Velocity)⟫_ℝ

@[fun_prop] theorem height_cont : Continuous height :=
  continuous_const.add (continuous_subtype_val.inner continuous_const)

theorem height_mem (e : Direction) : height e ∈ Icc (0:ℝ) 2 := by
  have h := abs_real_inner_le_norm (e:Velocity) (pole:Velocity)
  rw [unit_norm,unit_norm,one_mul,abs_le] at h
  unfold height
  constructor <;> linarith

def momentIntegrand (w : Velocity) (n : ℕ) (e : Direction) :=
  ⟪(e:Velocity),(pole:Velocity)⟫_ℝ * height e ^ n -
    n * ⟪(e:Velocity),w⟫_ℝ ^ 2 * height e ^ (n-1)

@[fun_prop] theorem momentIntegrand_cont (w : Velocity) (n : ℕ) :
    Continuous (momentIntegrand w n) := by unfold momentIntegrand; fun_prop

theorem moment_plane (hw : ‖w‖ = 1) (hp : ⟪(pole:Velocity),w⟫_ℝ = 0) (n : ℕ) :
    (∫ e, momentIntegrand w n e ∂surface) = 0 := by
  let X := cross (pole:Velocity) w
  refine rotational_zero (F := fun e => ⟪(e:Velocity),w⟫_ℝ * height e ^ n)
    X (by fun_prop) (momentIntegrand_cont _ _) ?_
  intro e t
  let d := rotate (flow X t) e
  have hd := flow_deriv X e t
  have h₁ : HasDerivAt (fun s => ⟪(rotate (flow X s) e:Velocity),w⟫_ℝ)
      ⟪(d:Velocity),(pole:Velocity)⟫_ℝ t := by
    refine (hd.inner ℝ (hasDerivAt_const _ w)).congr_deriv ?_
    rw [inner_zero_right,zero_add,Curvature.triple X]
    unfold X
    rw [cross_inner,real_inner_self_eq_norm_sq,hw,real_inner_comm (pole:Velocity) w,hp]
    simp
    rfl
  have h₂ : HasDerivAt (fun s => height (rotate (flow X s) e)) (-⟪(d:Velocity),w⟫_ℝ) t := by
    refine ((hd.inner ℝ (hasDerivAt_const _ (pole:Velocity))).const_add 1).congr_deriv ?_
    rw [inner_zero_right,zero_add,Curvature.triple X]
    unfold X
    rw [cross_inner,hp,real_inner_self_eq_norm_sq,unit_norm]
    simp
    rfl
  refine (h₁.mul (h₂.fun_pow n)).congr_deriv ?_
  change ⟪(d:Velocity),(pole:Velocity)⟫_ℝ * height d ^ n +
    ⟪(d:Velocity),w⟫_ℝ * (n * height d ^ (n-1) * -⟪(d:Velocity),w⟫_ℝ) = momentIntegrand w n d
  unfold momentIntegrand
  ring

theorem meridian_identity (u x y : ℝ) (hs : u^2 + x^2 + y^2 = 1) (n : ℕ) :
    (u*(1+u)^n - n*x^2*(1+u)^(n-1)) + (u*(1+u)^n - n*y^2*(1+u)^(n-1)) =
      (n+2:ℝ)*(1+u)^(n+1) - (2*(n+1):ℝ)*(1+u)^n := by
  cases n with
  | zero => norm_num; ring
  | succ n =>
    rw [Nat.succ_sub_one,Nat.cast_succ,pow_succ (1+u) (n+1),pow_succ (1+u) n]
    linear_combination -((n:ℝ)+1)*(1+u)^n * hs

theorem moment_recurrence (n : ℕ) :
    (n+2:ℝ) * (∫ e, height e ^ (n+1) ∂surface) =
      (2*(n+1):ℝ) * ∫ e, height e ^ n ∂surface := by
  have h := moment_plane (side_norm 1)
    (show ⟪(pole:Velocity),side 1⟫_ℝ = 0 from ray_side 1) n
  have g := moment_plane (normal_norm 1)
    (show ⟪(pole:Velocity),normal 1⟫_ℝ = 0 from ray_normal 1) n
  rw [← sub_eq_zero,← integral_const_mul,← integral_const_mul,
    ← integral_sub (compact_int (by fun_prop)) (compact_int (by fun_prop))]
  rw [← show (∫ e, momentIntegrand (side 1) n e ∂surface) +
    (∫ e, momentIntegrand (normal 1) n e ∂surface) = 0 by rw [h,g,add_zero],← integral_add (compact_int (momentIntegrand_cont _ _))
    (compact_int (momentIntegrand_cont _ _))]
  refine integral_congr_ae (ae_of_all _ fun e => ?_)
  have hs := columns_sq 1 (e:Velocity)
  rw [unit_norm,one_pow] at hs
  exact (meridian_identity _ _ _ hs n).symm

theorem moment (n : ℕ) :
    (∫ e, height e ^ n ∂surface) = 2*π * (2^(n+1)/((n:ℝ)+1)) := by
  induction n with
  | zero => simp only [pow_zero,integral_const,surface_mass,smul_eq_mul,Nat.cast_zero]; ring
  | succ n ih =>
    have h := moment_recurrence n
    rw [ih] at h
    rw [Nat.cast_succ,pow_succ _ (n+1)]
    field_simp at h ⊢
    linarith only [h]

end Fisher.LocalCap
end FengWangKac.Boltzmann
