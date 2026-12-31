import FengWangKac.BoltzmannHSEuDrift

/-! # Multilinearity and continuous dependence on unit directions -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

open Appendix.Regularized Decay
variable {c₀ A₀ Λ : ℝ}
open Viscosity Appendix.ClassicalUpgrade
open Appendix.ClassicalUpgrade.HigherOrder
namespace Smoothing

variable {ν₁ μ α₀ Λ₀ W H : ℝ} {β₁ : ℝ → ℝ}
variable {ξ ξ' y₀ y₁ y₂ : Velocity} {J : Spin}
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
variable {xs ys zs : List Velocity} {i j' n' : ℕ}
variable {g₁ g₂ : Velocity → ℝ} {i' k₀ k₁ n₀ n₁ : ℕ}
variable {k₂ k₃ : ℕ}
variable {I : Set ℝ} {t t₀ : ℝ} {u' : ℝ → Velocity → ℝ}
theorem fast_of_uniform (hu : Spacetime.Uniform I u) (ht : t ∈ I) : Fast (u t) := by
  intro k i
  obtain ⟨M,_,hm⟩ := hu k i
  exact ⟨M,hm t ht⟩

theorem Fast.scalar (hf : Fast f) (x : ℝ) : Fast (x • f) := by
  intro k i
  obtain ⟨M,hm⟩ := hf k i
  exact ⟨_,hm.scale x⟩

theorem scalar_dirs (hf : Fast f) (hw : Fits xs 1) (x : ℝ) :
    directions xs (x • f) = x • directions xs f := by
  induction xs generalizing f with
  | nil => rfl
  | cons y ys ih =>
    have he : along y (x • f) = x • along y f := by
      funext v
      rw [along,fderiv_const_smul (hf.c1.differentiable le_rfl v)]
      rfl
    rw [directions,he,directions,ih (hf.along (fits_cons.mp hw).1) (fits_cons.mp hw).2]

def axis (i : Fin 3) : Velocity := EuclideanSpace.basisFun (Fin 3) ℝ i

theorem axis_one (i : Fin 3) : ‖axis i‖ ≤ 1 :=
  ((EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one i).le

theorem along_expand (f : Velocity → ℝ) (ξ : Velocity) :
    along ξ f = ξ 0 • along (axis 0) f + ξ 1 • along (axis 1) f + ξ 2 • along (axis 2) f := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have he := e.sum_repr ξ
  rw [Fin.sum_univ_three] at he
  funext v
  conv_lhs => rw [along,← he,map_add,map_add,map_smul,map_smul,map_smul]
  rfl

theorem dirs_expand (hf : Fast f) (hw : Fits xs 1) (ξ : Velocity) (v : Velocity) :
    directions (ξ::xs) f v =
      ξ 0 * directions xs (along (axis 0) f) v +
      ξ 1 * directions xs (along (axis 1) f) v +
      ξ 2 * directions xs (along (axis 2) f) v := by
  have hi (i) := hf.along (axis_one i)
  have hj (i) := (hi i).scalar (ξ i)
  rw [directions,along_expand,add_dirs ((hj 0).add (hj 1)) (hj 2) hw,
    add_dirs (hj 0) (hj 1) hw,scalar_dirs (hi 0) hw,scalar_dirs (hi 1) hw,
    scalar_dirs (hi 2) hw]
  rfl

theorem unit_list {e : Fin n → Velocity} (he : ∀ i, ‖e i‖ ≤ 1) :
    Fits (List.ofFn e) 1 := by
  intro y hy
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
  exact he i

theorem joint_zero (hu : Stable I u) :
    ContinuousOn (Function.uncurry u) (I ×ˢ (Set.univ : Set Velocity)) := by
  obtain ⟨M,hM,hm⟩ := hu.variation 0 0
  intro p hp
  have hi := (fast_of_uniform hu.estimates hp.1).cont
  let D := I ×ˢ (Set.univ : Set Velocity)
  have hl : Tendsto (fun y : ℝ × Velocity => M*|y.1-p.1|) (𝓝[D] p) (𝓝 0) := by
    have hh : Continuous (fun y : ℝ × Velocity => M*|y.1-p.1|) := by fun_prop
    simpa using hh.continuousWithinAt (s := D) (x := p) |>.tendsto
  have hr : Tendsto (fun y : ℝ × Velocity => u y.1 y.2-u p.1 y.2) (𝓝[D] p) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hl
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [Real.norm_eq_abs]
    exact (hm _ hp.1 _ hy.1).size.bound _
  have hh := hr.add (hi.continuousAt.comp continuous_snd.continuousAt).continuousWithinAt.tendsto
  simpa only [Function.comp_def,sub_add_cancel,zero_add,Function.uncurry] using hh


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
