import FengWangKac.SharpBalanceRows
import FengWangKac.SharpFirstTest

/-! # Pointwise decomposition of an additive frozen collision test -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Balance
open DualFlux

variable {N r : ℕ} {l L G H p M B D : ℝ} {f g ψ : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ X Y : Velocity → Velocity}


def directed (f : Velocity → ℝ) (φ : Velocity → Velocity)
    (A : Configuration N → Configuration N) (V : Configuration N) (i j : Fin N) :=
  ⟪shiftScore f A V i,flux φ (V j,V i)⟫_ℝ + Skew.transport f φ (V i,V j)

theorem directed_pair (hφ : gradient ψ = φ) (f : Velocity → ℝ)
    (A : Configuration N → Configuration N) (V : Configuration N) (i j : Fin N) :
    ⟪A V i - A V j,collisionFlux (First.weight ψ) (V i) (V j)⟫_ℝ =
      directed f φ A V i j + directed f φ A V j i := by
  have he : collisionFlux (First.weight ψ) (V i) (V j) = flux φ (V j,V i) := by
    rw [collisionFlux,First.weight_gradient,hφ]; rfl
  have ht : ⟪logGradient f (V i),flux φ (V j,V i)⟫_ℝ -
      ⟪logGradient f (V j),flux φ (V j,V i)⟫_ℝ =
      ⟪φ (V i),collisionFlux f (V i) (V j)⟫_ℝ - ⟪φ (V j),collisionFlux f (V i) (V j)⟫_ℝ := by
    rw [← inner_sub_left,← inner_sub_left,flux,coulomb_symmetric,real_inner_comm]
    rfl
  simp only [he,directed,Skew.transport,shiftScore,Pi.sub_apply,productScore,
    flux_swap φ (V i) (V j),collisionFlux_swap f (V i) (V j),inner_neg_right,inner_sub_left]
  linarith only [ht]

theorem decompose (hn : 2 ≤ N) (μ : Measure Velocity) (f : Velocity → ℝ)
    (hφ : gradient ψ = φ) (A : Configuration N → Configuration N) (V : Configuration N) :
    frozenPairing (First.weight ψ) V (A V) = scale N *
      (centeredTerms μ f φ (shiftScore f A) V + responseTerm μ φ (shiftScore f A) V +
        sumLabel (drift μ f φ) V + sumLabel (column μ f φ) V) := by
  simp only [frozenPairing,directed_pair hφ f A V]
  rw [scaled_pairs hn]
  unfold directed
  rw [pairs_add,force_pairs hn μ,transport_pairs hn μ,centeredTerms]
  ring

end FengWangKac.Sharp.Balance
