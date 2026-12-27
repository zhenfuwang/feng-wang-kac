import FengWangKac.SharpSkewContraction
import FengWangKac.SharpDualTwistPair

/-! # Centering the skew contraction by subtracting the reference mean velocity -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Skew
open DualFlux

variable {N : ℕ} {f g ψ : Velocity → ℝ} {φ : Velocity → Velocity}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {G H l L : ℝ} {μ : Measure Velocity}

def divergenceMap (v : Velocity) : Velocity →L[ℝ] Velocity :=
  (innerSL ℝ (gradient weight v)).smulRight v -
    (⟪gradient weight v,v⟫_ℝ + 2 * weight v) • ContinuousLinearMap.id ℝ Velocity

def actionMap (v a : Velocity) : Velocity →L[ℝ] Velocity :=
  (ContinuousLinearMap.apply ℝ Velocity a).comp (K_linear v)

def contractionMap (φ : Velocity → Velocity) (v a : Velocity) : Velocity →L[ℝ] ℝ :=
  (innerSL ℝ (φ v)).comp (divergenceMap v + actionMap v a)

theorem contractionMap_apply (φ : Velocity → Velocity) (v a w : Velocity) :
    contractionMap φ v a w = contraction φ v w a := rfl

def meanVelocity (μ : Measure Velocity) := ∫ y, y ∂μ

theorem contraction_mean (hi : Integrable (fun w : Velocity => w) μ)
    (φ : Velocity → Velocity) (v w a : Velocity) :
    contraction φ v (w-meanVelocity μ) a =
      contraction φ v w a - ∫ y, contraction φ v y a ∂μ := by
  simp_rw [← contractionMap_apply φ v a]
  rw [map_sub,meanVelocity,← (contractionMap φ v a).integral_comp_comm hi]

theorem twistPairs_mean (hi : Integrable (fun w : Velocity => w) μ)
    (φ : Velocity → Velocity) (S : Configuration N → Configuration N)
    (V : Configuration N) (i j : Fin N) :
    twistPairs μ φ S V i j = -⟪φ (V i),K (V i) (V j-meanVelocity μ) (S V i)⟫_ℝ := by
  let L := actionMap (V i) (φ (V i))
  have he : (∫ w, twist φ (V i,w) ∂μ) = L (meanVelocity μ) := L.integral_comp_comm hi
  rw [twistPairs,he,show twist φ (V i,V j) = L (V j) from rfl,← map_sub]
  change ⟪_,K (V i) (V j-meanVelocity μ) (φ (V i))⟫_ℝ = _
  rw [K_skew,real_inner_comm (φ (V i))]

theorem shift_contraction (hi : Integrable (fun w : Velocity => w) μ)
    (f : Velocity → ℝ) (φ : Velocity → Velocity) (A : Configuration N → Configuration N)
    (V : Configuration N) (i j : Fin N) :
    contraction φ (V i) (V j-meanVelocity μ) (logGradient f (V i)) =
      contraction φ (V i) (V j-meanVelocity μ) (A V i) +
        twistPairs μ φ (shiftScore f A) V i j := by
  simp only [twistPairs_mean hi,shiftScore,Pi.sub_apply,productScore,map_sub,
    contraction,inner_add_right,inner_sub_right]
  ring

end FengWangKac.Sharp.Skew
