import FengWangKac.BoltzmannAccumulatedFlux

/-! # A common multiplicative comparison for every superlevel set -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Accumulated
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
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}
open CriticalTail (Ready)
variable {J₁ : Spin} {j₁ : ℕ} {a₃ a₄ a₅ h₀ χ₀ ι E₁ N₂ : ℝ}
open WindowMass LocalMass.Interior LocalMass.Kato
variable {F₁ Z₂ : ℝ → ℝ} {e W₂ D₂ X₁ H₃ ζ₀ : ℝ}

theorem contact (hl : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ T) (hM : 0 < M)
    (hY : 0 < Y) (hX : 0 < X)
    (hZ : ∀ t, 0 < Z₂ t) (hn : ∀ t, 0 ≤ F₁ t)
    (hd : ∀ t, HasDerivAt Z₂ (F₁ t * Z₂ t) t)
    (hh : tail M (u s) ≤ Z₂ s * (X*(T-s)))
    (he : Z₂ T * Y < tail M (u T)) :
    ∃ t ∈ Ioc s T, Z₂ t * Y ≤ tail M (u t) ∧
      -(Z₂ t * X) + F₁ t * (Z₂ t * Y) ≤ applyGate M (u t) (flux b γ (u t)) := by
  have hc : ContinuousOn (fun t => tail M (u t)) (Icc s T) :=
    continuity hl hs hM (Z := fun _ => M) continuousOn_const fun _ _ => le_rfl
  let Z := fun t => Z₂ t * (Y + X*(T-t))
  have hd' (t) : HasDerivAt Z (F₁ t * Z₂ t * (Y+X*(T-t)) - Z₂ t * X) t := by
    have hy := (((hasDerivAt_id' t).const_sub T).const_mul X).const_add Y
    simpa only [mul_neg,mul_one,sub_eq_add_neg] using (hd t).mul hy
  have hz : Continuous Z := continuous_iff_continuousAt.mpr fun t => (hd' t).continuousAt
  have ha : tail M (u s) - Z s < 0 := sub_neg.mpr
    (hh.trans_lt (mul_lt_mul_of_pos_left (lt_add_of_pos_left _ hY) (hZ s)))
  have h₀ : 0 ≤ tail M (u T) - Z T := by simpa [Z] using sub_nonneg.mpr he.le
  obtain ⟨t,hτ,h₁,h₂⟩ := Backward.first_zero (hc.sub hz.continuousOn) ha h₀ ht
  have he' : tail M (u t) = Z t := sub_eq_zero.mp h₁
  have hi := mul_nonneg hX.le (sub_nonneg.mpr hτ.2)
  refine ⟨t,hτ,he'.symm ▸ mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right hi) (hZ t).le,?_⟩
  have ht₀ := hs.trans hτ.1.le
  have hf := hl.density _ ht₀
  have hj := (derivative hl ht₀ M hf.measurable).sub (hd' t).hasDerivWithinAt
  have hy := Backward.left_slope hs hτ
    (hj.mono (show Icc (0:ℝ) T ⊆ Ici 0 from Icc_subset_Ici_self)) (by
      intro r hr
      simp only [Pi.sub_apply]
      rw [linear_exact hf hM,he']
      have hu := linear_upper hf (hl.density r (hs.trans hr.1)) hM hM
      have ha' : tail M (u r) < Z r := sub_neg.mp (h₂ r hr)
      linarith only [ha',hu])
  linarith only [hy,mul_nonneg (mul_nonneg (hn t) (hZ t).le) hi]

end Accumulated
end FengWangKac.Boltzmann.Continuation.Viscosity
