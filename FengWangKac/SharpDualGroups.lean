import FengWangKac.SharpDualReserve
import FengWangKac.SharpDualModes
import FengWangKac.SharpGeometryParallel

/-! # Two complementary groups and transport of their independent laws -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Ghost Rosenthal

abbrev Split (N n m : ℕ) := Fin n ⊕ Fin m ≃ Fin N

namespace Split

variable {N n m : ℕ} (e : Split N n m)

def left : Fin n ↪ Fin N :=
  ⟨fun i => e (.inl i),fun _ _ h => Sum.inl.inj (e.injective h)⟩

def right : Fin m ↪ Fin N :=
  ⟨fun j => e (.inr j),fun _ _ h => Sum.inr.inj (e.injective h)⟩

def flip : Split N m n := (Equiv.sumComm _ _).trans e

def passive (V : Configuration N) : Configuration n := V ∘ left e
def active (V : Configuration N) : Configuration m := V ∘ right e
def place (W : Configuration m) : Configuration N := joinBlocks e (0,W)

theorem disjoint (i : Fin n) (j : Fin m) : left e i ≠ right e j :=
  e.injective.ne (by simp)

theorem sum_parts {E : Type*} [AddCommMonoid E] (x : Fin N → E) :
    (∑ i, x i) = (∑ i, x (left e i)) + ∑ j, x (right e j) := by
  rw [← e.sum_comp x,Fintype.sum_sum_type]
  rfl

theorem passive_join (z : Configuration n × Configuration m) :
    passive e (joinBlocks e z) = z.1 :=
  funext fun i => joinBlocks_apply e z (.inl i)

theorem active_join (z : Configuration n × Configuration m) :
    active e (joinBlocks e z) = z.2 :=
  funext fun j => joinBlocks_apply e z (.inr j)

theorem place_left (W : Configuration m) (i : Fin n) : place e W (left e i) = 0 :=
  joinBlocks_apply e (0,W) (.inl i)

theorem place_right (W : Configuration m) (j : Fin m) : place e W (right e j) = W j :=
  joinBlocks_apply e (0,W) (.inr j)

theorem passive_smooth : ContDiff ℝ ∞ (passive e) :=
  contDiff_pi.mpr fun i => contDiff_apply ℝ Velocity (left e i)

theorem active_smooth : ContDiff ℝ ∞ (active e) :=
  contDiff_pi.mpr fun j => contDiff_apply ℝ Velocity (right e j)

theorem passive_update (V : Configuration N) (j : Fin m) (v : Velocity) :
    passive e (Function.update V (right e j) v) = passive e V :=
  funext fun i => Function.update_of_ne (disjoint e i j) _ _

theorem active_update (V : Configuration N) (j : Fin m) (v : Velocity) :
    active e (Function.update V (right e j) v) = Function.update (active e V) j v := by
  funext k
  by_cases hk : k = j
  · subst k
    simp [active]
  simp only [active,Function.comp_apply,Function.update_of_ne hk,
    Function.update_of_ne ((right e).injective.ne hk)]

theorem place_measurable : Measurable (place e) :=
  (joinBlocks e).measurable.comp (measurable_const.prodMk measurable_id)

theorem join_law (μ : Measure Velocity) [IsProbabilityMeasure μ] :
    MeasurePreserving (joinBlocks e) ((law μ n).prod (law μ m)) (law μ N) := by
  have h₁ := measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin n ⊕ Fin m => μ)
  have h₂ := measurePreserving_arrowCongr' (fun _ => μ) (fun _ => μ) e
    (MeasurableEquiv.refl Velocity) (fun _ => MeasurePreserving.id μ)
  exact h₂.comp h₁

theorem mode_place (V : Configuration N) (W : Configuration m) :
    modeSum V (place e W) = modeSum (active e V) W := by
  rw [modeSum,sum_parts e]
  simp only [place_left,place_right,map_zero,sum_const_zero,zero_add]
  rfl

theorem pair_place (p : Configuration N) (W : Configuration m) :
    pairing p (place e W) = pairing (active e p) W := by
  rw [pairing,sum_parts e]
  simp only [place_left,place_right,inner_zero_right,sum_const_zero,zero_add]
  rfl

theorem cost_place (V : Configuration N) (W : Configuration m) :
    dualCost V (place e W) = inverseCube V * ∑ j, dualSq (active e V j) (W j) := by
  rw [dualCost,sum_parts e]
  have hz (u : Velocity) : dualSq u 0 = 0 := by simp [dualSq]
  simp only [place_left,place_right,hz,sum_const_zero,zero_add]
  rfl

end Split
end FengWangKac.Sharp.DualFlux
