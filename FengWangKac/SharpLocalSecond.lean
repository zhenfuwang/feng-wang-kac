import FengWangKac.SharpLocalChain

/-!
# Second differences of marginal entropy

The discrete second difference is the average pair excess of the remaining
exchangeable law. The integrable expression is weighted by the density of
the conditioning block.
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp
open JointEntropyPair

variable {N j m : ℕ} {F : Configuration N → ℝ} {f : Velocity → ℝ}

def pairExcess (F : Configuration N → ℝ) (f : Velocity → ℝ) :=
  blockD F f 2 - 2 * blockD F f 1

theorem block_second (h : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f))
    (hf : PositiveDensity f) (e : Fin j ⊕ Fin m ≃ Fin N) (hm : 2 ≤ m) :
    let J := F ∘ joinBlocks e
    let g := fun x => leftMarginal J x * pairExcess (conditional J x) f
    Integrable g ∧ (∫ x, g x) = blockD F f (j+2) - 2 * blockD F f (j+1) + blockD F f j := by
  intro J g
  obtain ⟨h₁,i₁⟩ := block_increment h hF hf e (show 1 ≤ m by omega)
  obtain ⟨h₂,i₂⟩ := block_increment h hF hf e hm
  have eq : g = (fun x => leftMarginal J x * blockD (conditional J x) f 2) -
      (fun x => 2 * (leftMarginal J x * blockD (conditional J x) f 1)) := by
    funext x
    simp only [g,Pi.sub_apply,pairExcess,mul_sub,mul_left_comm (leftMarginal J x) 2]
  rw [eq]
  refine ⟨h₂.sub (h₁.const_mul 2),?_⟩
  rw [integral_sub' h₂ (h₁.const_mul 2),integral_const_mul,i₁,i₂]
  ring

end FengWangKac.Sharp
