import FengWangKac.LandauCutJetYoung

/-! # The weighted differential inequality with retained elliptic dissipation -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Cut

open Walk
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {ι : Type*} [Fintype ι]

def Dissipates (n m : ℕ) (K α : ℝ) (S : DiffusionFrame) (f g : Velocity → ℝ) (x : Velocity) :=
  squareRate n f g x ≤ α^2 * frameLaplacian S (orderedSquare n f) x +
    K * (orderedSquare n f x + weight m x^2) - α^2*energy n S f x

theorem Dissipates.mono (h : Dissipates n m₀ K α S f g x) (hk : K ≤ L) :
    Dissipates n m₀ L α S f g x :=
  le_trans h (sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_right hk
    (add_nonneg (square_nonneg _ _ _) (sq_nonneg _)))) le_rfl)

theorem dissipates (hn : 0 < n) (hm : 0 < M) (hC : 0 < C) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ ⦃ε R B f x S m₀⦄, 0 < ε → 0 < R → Data (2*R) B f →
      Frame ε f x S → Coercive c x S → Prior n m₀ M f x →
      Coefficients n C (bernsteinCutoff R x) (matrix ε R f) (source R) x →
      Dissipates n m₀ K (bernsteinCutoff R x) S f (rhs ε R f) x := by
  let D := 3^n*jetCost n M C c
  have hd : 0 < D := by unfold D jetCost; positivity
  refine ⟨D^2+3*D,by positivity,?_⟩
  intro ε R B f x S m₀ he hr hf hS hs hp ha
  have hb := defect_bound (bernsteinCutoff_range R x).1
    (fun I hi => hS.jet_bound he hr hf hc hm hC ha hs hp hi hn)
  have hj := jet_young hd.le (square_nonneg n f x) (energy_nonneg n S f x) (weight m₀ x)
    (bernsteinCutoff R x)
  unfold Dissipates
  rw [squareRate_eq hf.smooth S (bernsteinCutoff R x)]
  linarith only [hb.trans hj]

end Cut

end Landau

end FengWangKac
