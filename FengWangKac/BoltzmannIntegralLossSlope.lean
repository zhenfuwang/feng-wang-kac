import FengWangKac.BoltzmannIntegralLossClosure

/-! # Recovering a bound at a contact time from the cost on preceding intervals -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace IntegralLoss
open Superlevel
open Appendix.Regularized Fisher.LocalCap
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

/-- A multiplier for moving levels. The last condition measures the cost of an
interval on which every slice violates the same bound on the potential. -/
structure Ramp (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (s T : ℝ) (H : ℝ → ℝ) :
    Prop where
  continuous : ContinuousOn H (Icc s T)
  range : ∀ t ∈ Icc s T, H t ∈ Icc (1:ℝ) 2
  mono : MonotoneOn H (Icc s T)
  rise : ∀ y t K, s ≤ y → y < t → t ≤ T →
    (∀ z ∈ Ioc y t, ¬ Bound (u z) γ K) → 4*b.betaTwo*K*(t-y) ≤ H t-H y

theorem Ramp.restrict (h : Ramp b γ u s T H) (ha : s ≤ s₀) (hb : T₀ ≤ T) :
    Ramp b γ u s₀ T₀ H :=
  ⟨h.continuous.mono (Icc_subset_Icc ha hb),fun y hy =>
    h.range y (Icc_subset_Icc ha hb hy),h.mono.mono (Icc_subset_Icc ha hb),
    fun y t K hy hyt ht => h.rise y t K (ha.trans hy) hyt (ht.trans hb)⟩

/-- A differentiable upper support for the increments of the multiplier
controls the full potential even at exceptional times. -/
theorem Ramp.slope (h : Ramp b γ u s T H) (hl : S.Limit φ u)
    (hs : 0 ≤ s) (ht : t ∈ Ioc s T) (hM : 0 < M)
    (hd : HasDerivWithinAt Z d (Ici 0) t)
    (hh : ∀ y ∈ Ico s t, M*(H t-H y) < Z t-Z y) :
    ∃ K ≥ (0:ℝ), Bound (u t) γ K ∧ 4*b.betaTwo*K*M ≤ d := by
  have hβ := b.second_pos
  have hc : 0 < 4*b.betaTwo*M := by positivity
  have h₁ : 0 ≤ d := by
    refine Backward.left_slope hs ht (hd.mono Icc_subset_Ici_self) (fun y hy => ?_)
    exact sub_pos.mp (lt_of_le_of_lt (mul_nonneg hM.le (sub_nonneg.mpr
      (h.mono ⟨hy.1,hy.2.le.trans ht.2⟩ ⟨ht.1.le,ht.2⟩ hy.2.le))) (hh y hy))
  refine ⟨d/(4*b.betaTwo*M),div_nonneg h₁ hc.le,?_,le_of_eq (by field_simp)⟩
  refine bound_of_above fun K hK => bound_of_nearby hl hs ht.1 (fun r hr => ?_)
  by_contra! he
  let a := 4*b.betaTwo*M*K
  have ha : d < a := (div_lt_iff₀' hc).mp hK
  have hd' := hd.sub ((hasDerivAt_id' t).const_mul a).hasDerivWithinAt
  have hw := Backward.left_slope (hs.trans hr.1) (show t ∈ Ioc r T from ⟨hr.2,ht.2⟩)
    (hd'.mono Icc_subset_Ici_self) (fun y hy => by
      simp only [Pi.sub_apply]
      have hg := h.rise y t K (hr.1.trans hy.1) hy.2 ht.2
        (fun z hz => he z (Ioc_subset_Ioc_left hy.1 hz))
      have hj := (mul_le_mul_of_nonneg_left hg hM.le).trans_lt (hh y ⟨hr.1.trans hy.1,hy.2⟩)
      unfold a
      linarith only [hj])
  exact ha.not_ge (by simpa only [mul_one] using sub_nonneg.mp hw)

end IntegralLoss
end FengWangKac.Boltzmann.Continuation.Viscosity
