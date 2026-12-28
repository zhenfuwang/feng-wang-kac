import FengWangKac.LandauCutContractWord

/-! # The exact remainder for the cut off Coulomb diffusion -/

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

theorem matrix_smooth (he : 0 < ε) (hr : 0 < R) (hf : Data (2*R) B f) (i j : Fin 3) :
    ContDiff ℝ ∞ (matrix ε R f i j) :=
  ((bernsteinCutoff_smooth _).pow 2).mul
    (entry_smooth he (by positivity) hf.support hf.smooth.continuous i j)

theorem Frame.matrix_eq (hS : Frame ε f x S) (he : 0 < ε) (hf : Data (2*R) B f)
    (hg : ContDiff ℝ ∞ g) :
    Higher.contract (matrix ε R f) g x = bernsteinCutoff R x ^ 2 * frameLaplacian S g x := by
  rw [← hS.contract he hf (c2 hg)]
  simp only [Higher.contract,matrix,contraction,entry_apply,cons,nil,Finset.mul_sum,mul_assoc]

theorem Frame.remainder (hS : Frame ε f x S) (he : 0 < ε) (hr : 0 < R)
    (hf : Data (2*R) B f) (I : Word) :
    partialD I (rhs ε R f) x - bernsteinCutoff R x ^ 2 * frameLaplacian S (partialD I f) x =
      commutator (matrix ε R f) I f x + partialD I (reaction (source R) f) x := by
  have ha := matrix_smooth he hr hf
  rw [Cut.rhs_eq,add_word (contract_smooth ha hf.smooth) (reaction_smooth (source_smooth R) hf.smooth)]
  dsimp only
  rw [contract_word ha hf.smooth,hS.matrix_eq he hf (smooth hf.smooth I)]
  ring

end Cut

end Landau

end FengWangKac
