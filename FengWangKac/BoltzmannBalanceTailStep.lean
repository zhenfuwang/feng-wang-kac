import FengWangKac.BoltzmannBalanceTailHigh
import FengWangKac.BoltzmannBalanceTailClipped

/-! # A uniform two-regime induction for all density levels -/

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

/-- The full potential control can depend on the observation time.
Its value never enters the quantitative conditions. -/
structure Plan (b : Angular) (u : ℝ → Velocity → ℝ)
    (γ ν₀ l s T R B K P X V₀ I : ℝ) (n : ℕ) : Prop where
  power : 3 ≤ P
  level : 1 ≤ X
  increasing : 0 < exponent γ P
  prices : Prices γ P I K
  high : Upper b γ ν₀ l R B K P X V₀ n
  start : 0 ≤ s
  short : T-s ≤ duration b γ P K X V₀
  initial : Decay (u s) P (X/2^P)
  control : ∀ t ∈ Icc s T, ∃ Y, Control (u t) γ R Y
  moment : ∀ t ∈ Icc s T, Expected volume (Relaxation.weight n (u t)) B

def Step (u : ℝ → Velocity → ℝ) (γ s T P X K M : ℝ) :=
  ∀ t ∈ Icc s T, tail M (u t) ≤ X*M^(1-P) ∧
    CappedLoss.Bound (u t) γ M (rate γ P K X M)

theorem Plan.base (h : Plan b u γ ν₀ l s T R B K P X V₀ (Fisher.information f) n)
    (hl : S.Limit φ u) (hM : 0 < M) (hm : M ≤ 1) : Step u γ s T P X K M := by
  intro t ht
  have hu := h.start.trans ht.1
  have hf := hl.density t hu
  have he := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hM hm
    (by linarith only [h.power] : 1-P ≤ 0)
  exact ⟨(tail_le_one hf hM).trans (one_le_mul_of_one_le_of_one_le h.level he),
    h.prices.small S.soft h.power hf (inverse_of_limit hl hu) h.level hM hm⟩

theorem Plan.step (h : Plan b u γ ν₀ l s T R B K P X V₀ (Fisher.information f) n)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hM : 0 < M) (h₀ : Step u γ s T P X K (M/2)) : Step u γ s T P X K M := by
  have hx := one_pos.trans_le h.level
  have hk := h.prices.positive
  have hc (t) (ht : t ∈ Icc s T) :
      CappedLoss.Bound (u t) γ M (rate γ P K X M) := by
    have he := h.prices.double S.soft (hl.density t (h.start.trans ht.1)) hx
      (half_pos hM) (h₀ t ht).2 (h₀ t ht).1
    rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
  intro t ht
  refine ⟨?_,hc t ht⟩
  rcases le_total M V₀ with hm|hm
  · exact low hl h.start ht.1 h.increasing hk hx hM hm
      ((sub_le_sub_right ht.2 _).trans h.short) h.initial
      (fun y hy => hc y ⟨hy.1,hy.2.trans ht.2⟩)
  have hi := one_lt_rpow (by norm_num : (1:ℝ) < 2)
    (show 0 < P by linarith only [h.power])
  have hh := (h.initial M hM).trans_lt
    (mul_lt_mul_of_pos_right (div_lt_self hx hi) (show 0 < M^(1-P) by positivity))
  refine contact hl h.start ht.1 hM hh (fun y hy he => ?_)
  have hy' : y ∈ Icc s T := ⟨hy.1.le,hy.2.trans ht.2⟩
  obtain ⟨Y,ha⟩ := h.control y hy'
  exact (h.high M hm).negative hl hb (h.start.trans hy.1.le) hM hx (rate_pos _ _ hk hx hM)
    ha (h.moment y hy') (hc y hy') (h₀ y hy').1 he

end BalanceTail
end FengWangKac.Boltzmann.Continuation.Viscosity
