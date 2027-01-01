import FengWangKac.BoltzmannBalanceTailLifespan
import FengWangKac.BoltzmannBalanceTailSlice

/-! # Uniform continuation from weak Lp bounds below the loss threshold -/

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

theorem Range.excess (h : Range γ ν₀ P G₀) (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) :
    ∃ c > (0:ℝ), ∀ᶠ V : ℝ in atTop, ∀ s > (0:ℝ), ∀ t ∈ Icc s (s+c/V^(timePower γ P G₀)),
      Decay (u s) P (V^G₀/2^P) → Decay (u t) P (V^G₀) ∧ LocallyBounded u t := by
  obtain ⟨R,hR,hr⟩ := supply hl
  obtain ⟨k,ε,n,ho⟩ := h.orders S.soft hb.exponent.1
  obtain ⟨B,_,hw⟩ := hl.moment n ho.order
  obtain ⟨K,hk⟩ := prices γ P (Fisher.information f) h.below
  refine ⟨_,div_pos (HighTail.threshold_pos b) hk.positive,?_⟩
  filter_upwards [ho.upper h.growth S.soft hk.positive hR hb.lower_pos b B,eventually_ge_atTop 1]
    with V hv hV
  intro s hs t ht hi
  have hz : Window b u γ ν₀ l R B K P (V^G₀) V (Fisher.information f) n :=
    ⟨h.high.le,Real.one_le_rpow hV h.growth.le,h.below,hk,hv,hr,hw⟩
  refine hz.hold hl hb hc (h.critical S.soft hb.exponent.1) hs hi ht.1 ?_
  rw [length _ _ _ _ _ (one_pos.trans_le hV)]
  exact sub_le_iff_le_add'.mpr ht.2

/-- For large V the constants and the entire interval are independent
of the starting time. The premise is a bound on a single slice. -/
theorem Range.uniform (h : Range γ ν₀ P G₀) (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) :
    ∃ c > (0:ℝ), ∀ᶠ V : ℝ in atTop, ∀ s > (0:ℝ), ∀ t ∈ Icc s (s+c/V^(timePower γ P G₀)),
      HighTail.Weak (u s) P 1 (V^G₀/2^P/2) →
      Decay (u t) P (V^G₀) ∧ LocallyBounded u t := by
  obtain ⟨c,hc',hh⟩ := h.excess hl hb hc
  refine ⟨c,hc',?_⟩
  filter_upwards [hh,(tendsto_rpow_atTop h.growth).eventually
    (eventually_ge_atTop (2*2^P))] with V hV hv
  intro s hs t ht hi
  have hp : 1 ≤ V^G₀/2^P/2 := by
    rw [le_div_iff₀ zero_lt_two,one_mul,le_div_iff₀ (by positivity)]
    exact hv
  have he := of_weak (hl.density _ hs.le) (by linarith only [h.high]) hp hi
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
  exact hV s hs t ht he

end BalanceTail
end FengWangKac.Boltzmann.Continuation.Viscosity
