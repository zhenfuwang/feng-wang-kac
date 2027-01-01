import FengWangKac.BoltzmannThermalTailCubic
import FengWangKac.BoltzmannBalanceTailSlice

/-! # Propagation at a fixed angular threshold and controlled lower levels -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.ThermalTail
open HighTail (index index_mem)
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
open Relaxation
variable {u₀ : ℝ → Velocity → ℝ} {a₃ C₃ a₄ B₀ B₁ M₀ M₁ T₂ L₂ U₁ χ₀ : ℝ}

structure Setup (b : Angular) (γ ν₀ l R B K P X V₀ : ℝ) (n : ℕ) : Prop where
  power : 3 < P
  level : 1 ≤ X
  increasing : 0 < exponent γ P
  prices : Prices γ P (Morrey.price γ + 2) K
  high : Upper b γ ν₀ l R B K P X V₀ n

/-- Short time or control of the low levels for the entire interval. -/
def Low (u : ℝ → Velocity → ℝ) (b : Angular) (γ T K P X V₀ : ℝ) :=
  T ≤ duration b γ P K X V₀ ∨
    ∀ t ∈ Icc 0 T, ∀ M > (0:ℝ), M ≤ V₀ → tail M (u t) ≤ X*M^(1-P)

theorem Low.restrict (h : Low u b γ T K P X V₀) (ht : t ≤ T) : Low u b γ t K P X V₀ :=
  h.imp (fun hh => ht.trans hh) (fun hh r hr => hh r ⟨hr.1,hr.2.trans ht⟩)

structure ControlOn (b : Angular) (u : ℝ → Velocity → ℝ)
    (γ ν₀ l T R B K P X V₀ : ℝ) (n : ℕ) : Prop extends Setup b γ ν₀ l R B K P X V₀ n where
  lower : Low u b γ T K P X V₀
  initial : Decay (u 0) P (X/2^P)
  control : ∀ t ∈ Icc 0 T, ∃ Y, Control (u t) γ R Y
  moment : ∀ t ∈ Icc 0 T, Expected volume (Relaxation.weight n (u t)) B

theorem ControlOn.base (h : ControlOn b u γ ν₀ l T R B K P X V₀ n)
    (hl : S.Limit φ u) (hM : 0 < M) (hm : M ≤ 1) : Step u γ 0 T P X K M := by
  intro t ht
  have hu := ht.1
  have hf := hl.density t hu
  have he := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hM hm
    (by linarith only [h.power] : 1-P ≤ 0)
  exact ⟨(tail_le_one hf hM).trans (one_le_mul_of_one_le_of_one_le h.level he),
    small h.prices S.soft h.power.le hf h.level hM hm⟩

theorem ControlOn.step (h : ControlOn b u γ ν₀ l T R B K P X V₀ n)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hM : 0 < M) (h₀ : Step u γ 0 T P X K (M/2)) : Step u γ 0 T P X K M := by
  have hx := one_pos.trans_le h.level
  have hk := h.prices.positive
  have hc (t) (ht : t ∈ Icc 0 T) :
      CappedLoss.Bound (u t) γ M (rate γ P K X M) := by
    have he := h.prices.double S.soft (hl.density t ht.1) hx
      (half_pos hM) (h₀ t ht).2 (h₀ t ht).1
    rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
  intro t ht
  refine ⟨?_,hc t ht⟩
  rcases le_total M V₀ with hm|hm
  · rcases h.lower with hh|hh
    · exact low hl le_rfl ht.1 h.increasing hk hx hM hm
        (by simpa only [sub_zero] using ht.2.trans hh) h.initial
        (fun y hy => hc y ⟨hy.1,hy.2.trans ht.2⟩)
    exact hh t ht M hM hm
  have hi := one_lt_rpow (by norm_num : (1:ℝ) < 2)
    (show 0 < P by linarith only [h.power])
  have hh := (h.initial M hM).trans_lt
    (mul_lt_mul_of_pos_right (div_lt_self hx hi) (show 0 < M^(1-P) by positivity))
  refine contact hl le_rfl ht.1 hM hh (fun y hy he => ?_)
  have hy' : y ∈ Icc 0 T := ⟨hy.1.le,hy.2.trans ht.2⟩
  obtain ⟨Y,ha⟩ := h.control y hy'
  exact (h.high M hm).negative hl hb hy.1.le hM hx (rate_pos _ _ hk hx hM)
    ha (h.moment y hy') (hc y hy') (h₀ y hy').1 he

end BalanceTail.ThermalTail
end FengWangKac.Boltzmann.Continuation.Viscosity
