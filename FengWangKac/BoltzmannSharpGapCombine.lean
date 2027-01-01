import FengWangKac.BoltzmannSharpGapFine

/-! # Combining the monotone and integrable bounds at the critical dimension -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace SharpPeak
namespace Gaps
open Fisher.LocalCap Nested.Endpoint.Polynomial
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
open Peaks Smoothing
open Appendix.Regularized hiding height
variable {F B₀ : ℝ → ℝ}
variable {E₀ : Set ℝ} {U₁ U₂ V₁ : ℝ → ℝ} {F₀ : Finset ℝ} {a₀ a₁ a₂ b₀ b₁ X₀ : ℝ}

theorem combine {β : ℝ} (hβ : 0 < β) (hθ : θ*β = 1-θ) (h₁ : θ < 1) (hT : 0 ≤ T)
    (hm : MonotoneOn B₀ (Ici 0)) (hd : ∀ s t, 0 < s → s ≤ t → F s ≤ F t + (B₀ t - B₀ s))
    (hi : IntegrableOn (fun r => F r^(-β)) (Icc 0 T))
    (hy : ∀ᵐ r ∂volume.restrict (Icc 0 T), 0 < F r) (hz : ∀ t ∈ E₀, F t = 0) :
    Fine E₀ θ T := by
  intro ε hε
  let a := ε/2/(1+|B₀ T-B₀ 0|)
  have ha : 0 < a := by unfold a; positivity
  have hk : a*(B₀ T-B₀ 0) ≤ ε/2 := by
    have h : B₀ T-B₀ 0 ≤ 1+|B₀ T-B₀ 0| := by linarith [le_abs_self (B₀ T-B₀ 0)]
    refine (mul_le_mul_of_nonneg_left h ha.le).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity)
  let b := 2/a^β
  have hb : 0 < b := by unfold b; positivity
  let H := fun r => F r^(-β)
  obtain ⟨N,hN,hn⟩ := small hi hT (by positivity : 0 < ε/2/b)
  obtain ⟨δ,hδ,hδ'⟩ := scale (β := β) h₁ ha hN
  have hp := price_mono hi N
  refine ⟨δ,hδ,fun t => a*B₀ t + b*price H N t,?_,?_,?_⟩
  · intro s hs t ht hst
    exact add_le_add (mul_le_mul_of_nonneg_left (hm hs.1 ht.1 hst) ha.le)
      (mul_le_mul_of_nonneg_left (hp hs ht hst) hb.le)
  · have h₀ : price H N 0 = 0 := intervalIntegral.integral_same
    have hl : b*price H N T ≤ ε/2 := ((lt_div_iff₀' hb).mp hn).le
    dsimp only
    rw [h₀,mul_zero]
    linarith only [hk,hl]
  intro s t hs hst ht he hr
  have hc := sub_nonneg.mpr (hm hs (hs.trans hst.le) hst.le)
  have hh := sub_nonneg.mpr (hp ⟨hs,hst.le.trans ht⟩ ⟨hs.trans hst.le,ht⟩ hst.le)
  change 0 ≤ price H N t - price H N s at hh
  rcases le_total ((t-s)^θ) (a*(B₀ t-B₀ s)) with h|h
  · linarith only [h,mul_nonneg hb.le hh]
  have hw (r) (hr' : r ∈ Ioc s t) : a*F r ≤ (t-s)^θ := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ ha.le) h
    linarith only [hd r t (hs.trans_lt hr'.1) hr'.2,hz t he,hm hs (hs.trans hr'.1.le) hr'.1.le]
  have hl : (t-s)^θ ≤ b*(price H N t-price H N s) := by
    rw [price_inc hi N hs hst.le ht]
    exact extract hβ hθ ha hs hst ht hi hy (hδ' _ ⟨sub_pos.mpr hst,hr⟩) hw
  linarith only [hl,mul_nonneg ha.le hc]

end Gaps
end SharpPeak
end FengWangKac.Boltzmann.Continuation.Partial
