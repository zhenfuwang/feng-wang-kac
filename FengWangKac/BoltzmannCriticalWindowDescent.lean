import FengWangKac.BoltzmannCriticalWindowOuter

/-! # A forced descent estimate from the left derivative at first contact -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CriticalWindow
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap
open Comparison hiding remainder
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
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
open CriticalTail
open HighTail (index index_mem)
variable {F₁ : ℝ → ℝ} {e W₂ D₂ a₃ X₁ H₃ ζ₀ : ℝ}

/-- The rising part of the barrier pays for flux at times of bad exterior concentration. -/
theorem descent_mean (hl : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ T) (hM : 0 < M)
    (hY : 0 < Y) (hX : 0 < X) (hh : tail M (u s) ≤ X*(T-s))
    (hD : 0 < D) (hF : Continuous F₁) (hn : ∀ t, 0 ≤ F₁ t)
    (hb : D*(∫ t in s..T, F₁ t) ≤ Y/2) (he : Y < tail M (u T)) :
    ∃ t ∈ Ioc s T, Y/2 ≤ tail M (u t) ∧
      -X+D*F₁ t ≤ applyGate M (u t) (flux b γ (u t)) := by
  have hc : ContinuousOn (fun t => tail M (u t)) (Icc s T) :=
    continuity hl hs hM (Z := fun _ => M) continuousOn_const fun _ _ => le_rfl
  let Z := fun t => Y/2 + X*(T-t) + D*(∫ y in s..t, F₁ y)
  have hd (t) : HasDerivAt Z (-X+D*F₁ t) t := by
    have hy := (((hasDerivAt_id' t).const_sub T).const_mul X).const_add (Y/2)
    simpa only [mul_neg,mul_one] using hy.add ((primitive hF s t).const_mul D)
  have hz : Continuous Z := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have ha : tail M (u s) - Z s < 0 := by
    unfold Z
    rw [intervalIntegral.integral_same]
    linarith only [hh,hY]
  have h₀ : 0 ≤ tail M (u T) - Z T := by unfold Z; linarith only [he,hb]
  obtain ⟨t,hτ,h₁,h₂⟩ := Backward.first_zero (hc.sub hz.continuousOn) ha h₀ ht
  have he' : tail M (u t) = Z t := sub_eq_zero.mp h₁
  have hi : 0 ≤ ∫ y in s..t, F₁ y := intervalIntegral.integral_nonneg hτ.1.le fun y _ => hn y
  refine ⟨t,hτ,he'.symm ▸ ?_,?_⟩
  · exact (le_add_of_nonneg_right (mul_nonneg hX.le (sub_nonneg.mpr hτ.2))).trans
      (le_add_of_nonneg_right (mul_nonneg hD.le hi))
  have ht₀ := hs.trans hτ.1.le
  have hf := hl.density _ ht₀
  have hj := (derivative hl ht₀ M hf.measurable).sub (hd t).hasDerivWithinAt
  have hy := Backward.left_slope hs hτ
    (hj.mono (show Icc (0:ℝ) T ⊆ Ici 0 from Icc_subset_Ici_self)) (by
      intro r hr
      simp only [Pi.sub_apply]
      rw [linear_exact hf hM,he']
      have hu := linear_upper hf (hl.density r (hs.trans hr.1)) hM hM
      have ha' : tail M (u r) < Z r := sub_neg.mp (h₂ r hr)
      linarith only [ha',hu])
  exact sub_nonneg.mp hy

end CriticalWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
