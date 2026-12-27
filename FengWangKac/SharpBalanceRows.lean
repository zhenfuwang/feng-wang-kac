import FengWangKac.SharpBalancePairs
import FengWangKac.SharpBalanceResponse
import FengWangKac.SharpDualRate

/-! # Restoring the one-velocity means of the centered pair sums -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Balance
open DualFlux

variable {N r : ℕ} {l L G H p M B D : ℝ} {f g ψ : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ X Y : Velocity → Velocity}


def drift (μ : Measure Velocity) (f : Velocity → ℝ) (φ : Velocity → Velocity) (v : Velocity) :=
  ∫ w, Skew.transport f φ (v,w) ∂μ

def column (μ : Measure Velocity) (f : Velocity → ℝ) (φ : Velocity → Velocity) (w : Velocity) :=
  ∫ v, Skew.row μ (Skew.transport f φ) (v,w) ∂μ

def sumLabel (b : Velocity → ℝ) (V : Configuration N) := ∑ i, b (V i)

theorem transport_pairs (hn : 2 ≤ N) (μ : Measure Velocity)
    (f : Velocity → ℝ) (φ : Velocity → Velocity) (V : Configuration N) :
    totalPairs (fun i j => Skew.transport f φ (V i,V j)) =
      totalPairs (scalarRows μ (Skew.transport f φ) V) +
        sumLabel (drift μ f φ) V + sumLabel (column μ f φ) V := by
  have hc := (pairs_swap (fun i (_ : Fin N) => column μ f φ (V i))).trans
    (pairs_label hn (fun i => column μ f φ (V i)))
  rw [sumLabel,sumLabel,← hc,← pairs_label hn (fun i => drift μ f φ (V i)),
    ← pairs_add,← pairs_add]
  congr 1
  funext i j
  simp only [scalarRows,Skew.center,Skew.row,drift,column]
  ring

theorem force_pairs (hn : 2 ≤ N) (μ : Measure Velocity)
    (φ : Velocity → Velocity) (S : Configuration N → Configuration N) (V : Configuration N) :
    totalPairs (fun i j => ⟪S V i,flux φ (V j,V i)⟫_ℝ) =
      pairing (S V) (field μ φ V) + responseTerm μ φ S V := by
  have he : pairing (S V) (field μ φ V) =
      totalPairs (fun i j => ⟪S V i,flux φ (V j,V i)⟫_ℝ - ⟪S V i,response μ φ (V i)⟫_ℝ) := by
    simp only [pairing,field,real_inner_smul_right,inner_sum,inner_sub_right,← mul_sum,
      totalPairs,div_eq_inv_mul]
  rw [he,responseTerm,← pairs_label hn (fun i => ⟪S V i,response μ φ (V i)⟫_ℝ),← pairs_add]
  simp

end FengWangKac.Sharp.Balance
