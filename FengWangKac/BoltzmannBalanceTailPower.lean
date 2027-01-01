import FengWangKac.BoltzmannBalanceTailExponent

/-! # Continuation on an inverse time scale up to and including the loss exponent -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail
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

theorem Range.continue_on (h : Range γ ν₀ P G₀) (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2)
    (hq : 0 < Q) (hu : Q*timePower γ P G₀ < G₀) (K : ℝ) :
    ∀ᶠ H : ℝ in atTop, ∀ s > (0:ℝ), HighTail.Weak (u s) P 1 (K*H^Q) →
      ∀ t ∈ Icc s (s+1/H), LocallyBounded u t := by
  obtain ⟨a,ha,ha',ha₁⟩ := h.scale S.soft hq hu
  obtain ⟨c,hc',hh⟩ := h.uniform hl hb hc
  have he : 0 < (1:ℝ)/2^P/2 := by positivity
  filter_upwards [(tendsto_rpow_atTop ha).eventually hh,powers ha' he K,
    powers ha₁ hc' 1,eventually_gt_atTop 0] with H hH h₁ h₂ hp
  intro s hs hw t ht
  have hh' : 1/H ≤ c/(H^a)^(timePower γ P G₀) := by
    rw [div_le_div_iff₀ hp (by positivity),← Real.rpow_mul hp.le]
    rw [Real.rpow_one] at h₂
    exact h₂.le
  refine (hH s hs t ⟨ht.1,ht.2.trans (add_le_add_left hh' _)⟩
    (fun L hL => (hw L hL).trans (h₁.le.trans_eq ?_))).2
  rw [← Real.rpow_mul hp.le]
  ring

theorem subcritical (hγ : VerySoft γ) (hν : 0 < ν₀) (hP : 3 < P) (hp : 0 ≤ exponent γ P)
    (hq : 0 < Q) (hu : Q*ν₀ < P*(3+γ+ν₀)-3) :
    ∃ G₀ p₀, p₀ < P ∧ Range γ ν₀ p₀ G₀ ∧ Q*timePower γ p₀ G₀ < G₀ := by
  have hh : 0 < 3+γ+ν₀ := by linarith only [hγ.1,hν]
  obtain ⟨p,hp',hp₀⟩ := exists_between (max_lt hP
    ((div_lt_iff₀ hh).mpr (by linarith only [hu] : Q*ν₀+3 < P*(3+γ+ν₀))))
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hp'
  have he : 0 < exponent γ p := by
    unfold exponent at *
    linarith only [hp,mul_lt_mul_of_pos_right hp₀ (HighTail.index_mem hγ).1]
  obtain ⟨g,hg,hg'⟩ := choose_growth hγ hν ha he hq
    (by linarith only [(div_lt_iff₀ hh).mp hb])
  exact ⟨g,p,hp₀,hg,hg'⟩

theorem continuation (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2)
    (hP : 3 < P) (hp : 0 ≤ exponent γ P)
    (hq : 0 < Q) (hu : Q*ν₀ < P*(3+γ+ν₀)-3) (K : ℝ) :
    ∀ᶠ H : ℝ in atTop, ∀ s > (0:ℝ), HighTail.Weak (u s) P 1 (K*H^Q) →
      ∀ t ∈ Icc s (s+1/H), LocallyBounded u t := by
  obtain ⟨g,p,he,h,h'⟩ := subcritical S.soft hb.exponent.1 hP hp hq hu
  filter_upwards [h.continue_on hl hb hc hq h' K] with H hH
  intro s hs hw
  exact hH s hs (fun L hL => (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hL he.le) (size_nn _ _)).trans (hw L hL))

end BalanceTail
end FengWangKac.Boltzmann.Continuation.Viscosity
