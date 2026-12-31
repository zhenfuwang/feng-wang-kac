import FengWangKac.BoltzmannHSUeBranches

/-! # Weighted Hölder bounds on directional derivatives -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder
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

def Size (k : ℕ) (M : ℝ) (f : Velocity → ℝ) : Prop :=
  ∀ v, |f v| ≤ M*tail k v

def Shift (k : ℕ) (α M : ℝ) (f : Velocity → ℝ) : Prop :=
  ∀ ⦃h x⦄, h ∈ Ioc (0:ℝ) 1 → ‖x‖ ≤ h → ∀ v, |inc x f v| ≤ M*h^α*tail k v

/-- Uniform estimates for all lists of unit directions. At order d the
last component has a prescribed power modulus. -/
def Holder (k : ℕ) (α M : ℝ) : ℕ → (Velocity → ℝ) → Prop
  | 0, f => Size k M f ∧ Continuous f ∧ Shift k α M f
  | d+1, f => Size k M f ∧ ContDiff ℝ 1 f ∧
      ∀ ⦃ξ⦄, ‖ξ‖ ≤ 1 → Holder k α M d (along ξ f)

theorem Holder.size (hf : Holder k α M d f) : Size k M f := by
  cases d <;> exact hf.1

theorem Holder.cont (hf : Holder k α M d f) : Continuous f := by
  cases d with
  | zero => exact hf.2.1
  | succ d => exact hf.2.1.continuous

theorem Holder.c1 (hf : Holder k α M (d+1) f) : ContDiff ℝ 1 f := hf.2.1

theorem Holder.next (hf : Holder k α M (d+1) f) (hξ : ‖ξ‖ ≤ 1) :
    Holder k α M d (along ξ f) := hf.2.2 hξ

theorem Size.bound (hf : Size k M f) (v : Velocity) : |f v| ≤ M :=
  (hf v).trans (mul_le_of_le_one_right
    (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hf 0)) (tail_pos k 0)) (tail_one _ _))

theorem Holder.nonneg (hf : Holder k α M d f) : 0 ≤ M :=
  (abs_nonneg _).trans (hf.size.bound 0)

theorem Holder.smooth (hf : Holder k α M d f) :
    ContDiff ℝ (d : WithTop ℕ∞) f := by
  induction d generalizing f with
  | zero => exact contDiff_zero.mpr hf.cont
  | succ d ih =>
    rw [Nat.cast_succ]
    refine (contDiff_succ_iff_fderiv (n := (d : WithTop ℕ∞))).mpr
      ⟨hf.c1.differentiable le_rfl,by simp,?_⟩
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    let π' := fun i : Fin 3 => (EuclideanSpace.proj i : Velocity →L[ℝ] ℝ)
    have he : fderiv ℝ f = fun v => ∑ i, (along (e i) f v) • π' i := by
      ext v y
      conv_lhs => rw [← e.sum_repr y,map_sum]
      rw [ContinuousLinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
      rfl
    rw [he]
    exact ContDiff.sum fun i _ =>
      (ih (hf.next (e.norm_eq_one i).le)).smul contDiff_const

theorem Holder.top (hf : Holder k α M d f) (hxs : Fits xs 1) (hn : xs.length = d) :
    Holder k α M 0 (directions xs f) := by
  induction xs generalizing f d with
  | nil => subst d; exact hf
  | cons ξ xs ih =>
    subst d
    exact ih (hf.next (fits_cons.mp hxs).1) (fits_cons.mp hxs).2 rfl

end Appendix.ClassicalUpgrade.HigherOrder
end FengWangKac.Boltzmann
