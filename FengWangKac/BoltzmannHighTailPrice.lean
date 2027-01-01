import FengWangKac.BoltzmannHighTailIncrement

/-! # Optimizing the spatial split for one density increment -/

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

/-- The charge at height M for excess mass X. -/
def price (γ M X : ℝ) : ℝ :=
  2*(Morrey.price γ+1)*(M^(-γ/3)*X^(1+γ/3))

theorem price_nonneg (γ : ℝ) (hM : 0 < M) (hX : 0 ≤ X) : 0 ≤ price γ M X := by
  have hp := Morrey.price_nonneg γ
  unfold price
  positivity

theorem optimize (hM : 0 < M) (hX : 0 < X) (γ : ℝ) :
    ∃ a > (0:ℝ), 2*M*a^γ*(a^3*Morrey.price γ)+a^γ*(2*X) = price γ M X := by
  let a := (X/M)^((1:ℝ)/3)
  have hu := div_pos hX hM
  have ha : a^3 = X/M := by
    unfold a
    rw [← Real.rpow_natCast,← Real.rpow_mul hu.le]
    norm_num
  have hb : a^γ = X^(γ/3)/M^(γ/3) := by
    unfold a
    rw [← Real.rpow_mul hu.le,show 1/3*γ = γ/3 by ring,Real.div_rpow hX.le hM.le]
  refine ⟨a,by unfold a; positivity,?_⟩
  rw [ha,hb,price,neg_div,Real.rpow_neg hM.le,Real.rpow_add hX,Real.rpow_one]
  field_simp

theorem raise (hf : Density f) (hγ : VerySoft γ) (hM : 0 < M)
    (hh : CappedLoss.Bound f γ (2*M) K) (he : tail (2*M) f ≤ 2*X) :
    CappedLoss.Bound f γ (2*(2*M)) (K+price γ M X) := by
  have hn := tail_nn (2*M) f
  have hX : 0 ≤ X := by linarith only [he,hn]
  rcases hX.eq_or_lt with h|h
  · have hu := (tail_zero hf (by positivity : 0 < 2*M)).mp (by linarith only [h,he,hn])
    intro v
    have hv : (fun w => ‖w-v‖^γ*min (f w) (2*(2*M))) =ᵐ[volume]
        (fun w => ‖w-v‖^γ*min (f w) (2*M)) := by
      filter_upwards [hu] with w hw
      rw [min_eq_left hw,min_eq_left (show f w ≤ 2*(2*M) by linarith only [hw,hM])]
    exact ⟨(hh v).integrable.congr hv.symm,(integral_congr_ae hv).trans_le
      ((hh v).le.trans (le_add_of_nonneg_right (price_nonneg γ hM hX)))⟩
  obtain ⟨a,ha,ha'⟩ := optimize hM h γ
  rw [← ha']
  exact increment hf hγ hM ha hh he

end HighTail
end FengWangKac.Boltzmann.Continuation.Viscosity
