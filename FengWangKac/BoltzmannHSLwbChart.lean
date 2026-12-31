import FengWangKac.BoltzmannHSLwbShell
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Smooth local angular coordinates for the one-pair resolvent -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def reflect (a : Velocity) : Velocity →L[ℝ] Velocity :=
  (2:ℝ) • ContinuousLinearMap.smulRightL ℝ Velocity Velocity (innerSL ℝ a) a - 1

theorem reflect_axial (d : Direction) :
    reflect d = (axial d).toContinuousLinearEquiv.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro x
  change (2:ℝ) • (⟪(d:Velocity),x⟫_ℝ • (d:Velocity)) - x = axial d x
  rw [axial,Submodule.reflection_singleton_apply,unit_norm]
  simp only [RCLike.ofReal_one,one_pow,div_one,two_smul]

theorem reflect_smooth : ContDiff ℝ ∞ reflect := by
  let B : Velocity →L[ℝ] Velocity →L[ℝ] Velocity →L[ℝ] Velocity :=
    (ContinuousLinearMap.smulRightL ℝ Velocity Velocity).comp (innerSL ℝ)
  have hh : ContDiff ℝ ∞ (fun a => B a a) := B.contDiff.clm_apply contDiff_id
  change ContDiff ℝ ∞ (fun a => (2:ℝ) • B a a - 1)
  exact ((contDiff_const (c := (2:ℝ))).smul hh).sub contDiff_const

theorem speed_smooth {q : X → Pair} {x₀ : X} (hq : ContDiffAt ℝ ∞ q x₀)
    (hx : speed (q x₀) ≠ 0) : ContDiffAt ℝ ∞ (fun x => speed (q x)) x₀ :=
  (hq.fst.sub hq.snd).norm ℝ (norm_ne_zero_iff.mp hx)

theorem direction_smooth {q : X → Pair} {x₀ : X} (hq : ContDiffAt ℝ ∞ q x₀)
    (hx : speed (q x₀) ≠ 0) : ContDiffAt ℝ ∞ (fun x => (incoming (q x):Velocity)) x₀ := by
  have hr := speed_smooth hq hx
  refine ((hr.inv hx).smul (hq.fst.sub hq.snd)).congr_of_eventuallyEq ?_
  filter_upwards [hr.continuousAt.eventually_ne hx] with x h
  exact incoming_eq h

def chart (e : Direction) (p : Pair) : Velocity →L[ℝ] Velocity :=
  reflect (incoming (e,-(incoming p:Velocity)))

theorem chart_regular (p : Pair) :
    speed (incoming p,-(incoming p:Velocity)) ≠ 0 := by
  unfold speed relative
  change ‖(incoming p:Velocity) - -(incoming p:Velocity)‖ ≠ 0
  rw [sub_neg_eq_add,← two_smul ℝ,norm_smul,unit_norm,mul_one]
  norm_num

theorem chart_smooth {q : X → Pair} {x₀ : X} (hq : ContDiffAt ℝ ∞ q x₀)
    (hx : speed (q x₀) ≠ 0) :
    ContDiffAt ℝ ∞ (fun x => chart (incoming (q x₀)) (q x)) x₀ :=
  reflect_smooth.contDiffAt.comp x₀
    (direction_smooth (contDiffAt_const.prodMk (direction_smooth hq hx).neg)
      (chart_regular _))

theorem chart_response (hP : Resolvent P) (ht : 0 < t)
    (hf : Continuous F) (i j : Fin n) (V : Configuration n) (p : Pair) (e : Direction)
    (he : speed (e,-(incoming p:Velocity)) ≠ 0) :
    P t (sectionOf i j hf V (center p) (speed p)) (incoming p) =
    P t (sample i j hf (V,center p,speed p,chart e p)) e := by
  let R := axial (incoming (e,-(incoming p:Velocity)))
  have hh : turn R e = incoming p := Subtype.ext (bisector_sends _ _ he)
  rw [chart,reflect_axial,sample_rotate,hP.covariant ht,rotate_apply,hh]

end ParticleFI
end FengWangKac.Boltzmann
