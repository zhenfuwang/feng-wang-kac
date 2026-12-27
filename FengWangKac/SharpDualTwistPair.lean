import FengWangKac.SharpDualTwistField

/-! # Ordered-pair form of the centered skew action -/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Rosenthal Ghost Split

variable {N n m r : ℕ} {l L G H p M B D : ℝ} {f g : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A C F : Configuration N → Configuration N}
  {φ : Velocity → Velocity} {k : ℕ} {μ : Measure Velocity} {d : Layout N n k}


def twistPairs (μ : Measure Velocity) (φ : Velocity → Velocity)
    (S : Configuration N → Configuration N) (V : Configuration N) (i j : Fin N) :=
  ⟪S V i,twist φ (V i,V j) - ∫ w, twist φ (V i,w) ∂μ⟫_ℝ

theorem twistPairs_eq (μ : Measure Velocity) (φ : Velocity → Velocity)
    (S : Configuration N → Configuration N) (V : Configuration N) (d : Layout N n k) :
    crossPairs d (twistPairs μ φ S V) = pairing (S V) (twistField d μ φ V) := by
  rw [twistField,pair_place,leading_active,pairing]
  simp only [twistRows,fluctuation,Function.comp_apply,real_inner_smul_right,inner_sum,
    ← mul_sum,twistPairs,crossPairs,div_eq_inv_mul]

theorem twistPairs_row [IsProbabilityMeasure μ] (hc : Continuous φ)
    (hb : Integrable (fun w => bracket w^2) μ) (S : Configuration N → Configuration N)
    (V : Configuration N) (i j : Fin N) :
    twistPairs μ φ S V i j = -Skew.row μ (Skew.skew φ (S V i)) (V i,V j) := by
  have he := (innerSL ℝ (S V i)).integral_comp_comm (twist_int hc hb (V i))
  change (∫ w, ⟪S V i,twist φ (V i,w)⟫_ℝ ∂μ) =
    ⟪S V i,∫ w, twist φ (V i,w) ∂μ⟫_ℝ at he
  rw [twistPairs,inner_sub_right,← he]
  have hk (w) : ⟪S V i,twist φ (V i,w)⟫_ℝ = -Skew.skew φ (S V i) (V i,w) := by
    rw [twist,Skew.K_skew,real_inner_comm (φ (V i))]
    rfl
  simp only [hk,Skew.row,integral_neg]
  ring

end FengWangKac.Sharp.DualFlux
