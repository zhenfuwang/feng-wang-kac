import FengWangKac.SharpDualTesting
import FengWangKac.SharpDualComparison

/-! # The reference divergence cancels the shifted score on an active sample -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.DualFlux.Split

variable {N n m : ℕ} (e : Split N n m) {ε G H : ℝ} {f : Velocity → ℝ}
  {P : Configuration N → ℝ} {A : Configuration N → Configuration N}

def scorePair (S : Configuration N → Configuration N) (ε : ℝ)
    (q : Configuration n → AffineMode) (V : Configuration N) :=
  pairing (S V) (compensator e ε q V)

theorem scorePair_eq (S : Configuration N → Configuration N) (ε : ℝ)
    (q : Configuration n → AffineMode) (V : Configuration N) :
    scorePair e S ε q V =
      (∑ j, ⟪S V (right e j),direction e ε (q (passive e V)) j V⟫_ℝ) / m := by
  rw [scorePair,compensator,pair_place,pairing,div_eq_inv_mul,mul_sum]
  exact sum_congr rfl fun j _ => real_inner_smul_right _ _ _

def component (P : Configuration N → ℝ) (f : Velocity → ℝ)
    (A : Configuration N → Configuration N) (ε : ℝ) (z : AffineMode) (V : Configuration N) :=
  (scorePair e (shiftScore f A) ε (fun _ => z) V + groupDivergence f ε (active e V) z) * P V

theorem component_eq (ε : ℝ) (z : AffineMode) (V : Configuration N) :
    component e P f A ε z V =
    (∑ j, weakTest P A (direction e ε z j) (right e j) V) / m := by
  rw [component,scorePair_eq,groupDivergence,← add_div,div_mul_eq_mul_div,
    ← sum_add_distrib,sum_mul]
  refine congrArg (· / (m:ℝ)) (sum_congr rfl ?_)
  intro j _
  have he : modeField (fun w => regInv ε (Function.update (active e V) j w) z)
      (active e V j) = direction e ε z j V := by
    rw [modeField,Function.update_eq_self]
    rfl
  simp only [he,weakTest,direction_div,shiftScore,Pi.sub_apply,productScore,inner_sub_left]
  rw [real_inner_comm (logGradient f (active e V j)) (direction e ε z j V)]
  change (⟪A V (right e j),_⟫_ℝ - ⟪logGradient f (active e V j),_⟫_ℝ + _) * P V = _
  ring

theorem component_integrable (hε : 0 < ε) (h : FluxBounds f G H)
    (ha : HasWeakScore P A) (hi : Integrable P) (z : AffineMode) :
    Integrable (component e P f A ε z) := by
  simp_rw [funext (component_eq (P := P) (A := A) (f := f) e ε z)]
  exact (integrable_finset_sum _ fun j _ => (direction_integrable e hε h ha hi z j).1).div_const _

theorem component_zero (hε : 0 < ε) (h : FluxBounds f G H)
    (ha : HasWeakScore P A) (hi : Integrable P) (z : AffineMode)
    (w : Configuration n → ℝ)
    (hw : Integrable (fun V => w (passive e V) * component e P f A ε z V)) :
    (∫ V, w (passive e V) * component e P f A ε z V) = 0 := by
  refine passive_extension e (component_integrable e hε h ha hi z) ?_ w hw
  intro a hc hk
  have hh (j) := direction_zero e hε h ha hi z j hc hk
  simp_rw [component_eq,← mul_div_assoc,mul_sum]
  rw [integral_div,integral_finset_sum _ fun j _ => (hh j).1]
  simp only [fun j => (hh j).2,sum_const_zero,zero_div]

end FengWangKac.Sharp.DualFlux.Split
