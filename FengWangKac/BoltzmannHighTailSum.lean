import FengWangKac.BoltzmannHighTailDiscount

/-! # Summing discounted excess charges at the endpoint index -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace HighTail
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}

def discount (θ : ℝ) := (2:ℝ)^(θ-1)

theorem discount_lt (hθ : θ ∈ Ioo (0:ℝ) 1) : discount θ < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hθ.2)

theorem recursion (hf : Density f) (hM : 0 < M) (hθ : θ ∈ Ioo (0:ℝ) 1) :
    unitCost f θ M ≤ M*(Superlevel.size M f)^θ + discount θ*unitCost f θ (2*M) := by
  have he : M^(1-θ) = discount θ*(2*M)^(1-θ) := by
    unfold discount
    rw [Real.mul_rpow (by norm_num) hM.le,← mul_assoc,← Real.rpow_add (by norm_num),
      show θ-1+(1-θ) = 0 by ring,Real.rpow_zero,one_mul]
  refine (discounted hf hM hθ hM le_rfl).trans_eq ?_
  rw [he,mul_assoc,unitCost]

theorem Lorentz.sum (h : Lorentz f θ M X) (hf : Density f) (hM : 0 < M)
    (hθ : θ ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, unitCost f θ (2^i*M)) ≤ 2/(1-discount θ)*X := by
  let U := fun i : ℕ => unitCost f θ (2^i*M)
  let S₀ := ∑ i ∈ Finset.range n, U i
  have hu := (h.shift hM n).unit hf (by positivity) hθ
  have hn := (unit_nn hM f θ).trans (h.unit hf hM hθ)
  have hp : 0 ≤ discount θ := by unfold discount; positivity
  have hi : (∑ i ∈ Finset.range n, U (i+1)) ≤ S₀+X := by
    have he := Finset.sum_range_succ' U n
    rw [Finset.sum_range_succ] at he
    refine (le_add_of_nonneg_right (show 0 ≤ U 0 from unit_nn (by positivity) _ _)).trans ?_
    rw [← he]
    exact add_le_add_left hu _
  have hs : S₀ ≤ X + discount θ*(S₀+X) := by
    refine le_trans ?_ (add_le_add (h n) (mul_le_mul_of_nonneg_left hi hp))
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold U
    rw [pow_succ',mul_assoc (2:ℝ) (2^i)]
    exact recursion hf (by positivity) hθ
  change S₀ ≤ _
  rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr (discount_lt hθ))]
  linarith only [hs,mul_le_mul_of_nonneg_right (discount_lt hθ).le hn]

end HighTail
end FengWangKac.Boltzmann.Continuation.Viscosity
