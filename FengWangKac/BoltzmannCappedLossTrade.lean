import FengWangKac.BoltzmannCappedLossSingle

/-! # Bounded averages on a subsequence force regularity of the given slice -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CappedLoss
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}

open LocalMass LocalMass.Interior LocalMass.Kato
open MassTime (radius_pos radius_one twice)
variable {P₂ : ℕ → ℝ → ℝ} {W₂ : ℕ → ℝ}
open Partial Partial.Smoothing CapMass CriticalTrace

def partialCost (u : ℝ → Velocity → ℝ) (γ : ℝ) (n : ℕ) (t : ℝ) :=
  ∑ i ∈ Finset.range n, charge u γ i t

theorem pressure_bound (hl : S.Limit φ u) (ht : 0 ≤ t) (hκ : 2 ≤ κ)
    (hc : 0 ≤ C) (hh : κ ≤ -γ) (hn : partialCost u γ n t ≤ C*n) :
    Budget (u t) (MassTime.radius n) κ (1+(2^κ*C)*(n+1)) := by
  have hf := hl.density _ ht
  have hm (i) : Mass (u t) (-κ) i (charge u γ i t) := by
    intro x
    refine (le_most hf (MassTime.radius i) x).trans ?_
    rw [neg_neg]
    refine le_trans (le_of_eq (show most (u t) (MassTime.radius i) =
        charge u γ i t*(MassTime.radius i)^(-γ) by
      rw [charge,div_mul_cancel₀ _ (Real.rpow_pos_of_pos (radius_pos i) _).ne'])) ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (radius_pos i) (radius_one i) hh)
      (charge_nonneg hl ht _)
  have hg : VerySoft (-κ) := ⟨by linarith only [S.soft.1,hh],by linarith only [hκ]⟩
  intro x
  have he := shells hf hg hm n x
  rw [neg_neg] at he
  refine he.trans (add_le_add_left ?_ 1)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hn.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right zero_le_one) hc)) (by positivity)

theorem small_weight (hm : 0 < m) (ha : κ < j) (he : 0 < ε) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, (MassTime.radius n)^j ≤
      ε / (1+C*(n+1))^m * (MassTime.radius n)^κ := by
  have hd := div_pos (sub_pos.mpr ha) hm
  filter_upwards [(dyadic_small hd C).eventually
    (ge_mem_nhds (Real.rpow_pos_of_pos he m⁻¹))] with n hn
  have hr := radius_pos n
  have hh := Real.rpow_le_rpow (by positivity) hn hm.le
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hr.le,div_mul_cancel₀ _ hm.ne',Real.rpow_inv_rpow he.le hm.ne',
    Real.rpow_sub hr] at hh
  rw [← div_le_iff₀ (by positivity : 0 < (MassTime.radius n)^κ),le_div_iff₀' (by positivity)]
  exact hh

end CappedLoss
end FengWangKac.Boltzmann.Continuation.Viscosity
