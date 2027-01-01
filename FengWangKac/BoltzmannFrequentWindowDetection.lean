import FengWangKac.BoltzmannFrequentWindowGrid
import FengWangKac.BoltzmannFrequentWindowDyadic

/-! # Simultaneous detection for all mixed exponents along one sequence -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace FrequentWindow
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
open Partial hiding frequency
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}
open CriticalTail
open HighTail (index index_mem)
variable {F₁ : ℝ → ℝ} {e W₂ D₂ a₃ X₁ H₃ ζ₀ : ℝ}
variable {J₀ J₁ H₄ H₅ M₀ ε₀ : ℝ}
open LossWindow CriticalWindow
variable {p₁ q₁ w₀ ε₁ ε₂ κ₀ η₀ η₁ : ℝ}
open MixedWindow
variable {X₀ X₂ Y₂ M₁ M₂ D₃ N₂ N₃ a₄ b₂ : ℝ} {b₃ : ℕ} {F₂ : ℕ → ℝ}
variable {g₂ : ℕ → ℕ} {m₂ : ℕ}

theorem detect (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hr : ∀ y ≥ 0, Ready (u y) γ R)
    (ha : 0 < BalanceTail.exponent γ Q) (hk : Prices γ Q (Fisher.information f) K)
    (hc : γ+ν₀ < -2) (ht : 0 < T)
    (h : Choice b ν₀ l R (8*K) P Q L δ)
    (hP : 0 < P) (he : P*(3+γ+ν₀) = 3) (hq : 3 ≤ Q)
    (hW : 1 < W₀) (hG : 0 < G₀) (hd : 0 < d) (hq' : Q-3 < d*(Q-P))
    (hg : Grid u γ Q G₀ W₀ K T (lagFactor b γ Q K) F₂ g₂)
    (hm : ∀ i : ℕ, 1 ≤ i → ∀ M > (0:ℝ), M < (W₀^i)^d →
      frequency γ Q (size G₀ W₀ Q i) M ≤ (2:ℝ)^(m₂*i))
    (hq₁ : 0 ≤ q₁) (hp : 2 ≤ p₁) (hscale : q₁*ν₀ = p₁*(3+γ+ν₀)-3) (hstop : q₁*index γ ≤ 1) (hC : 0 < C) :
    ∀ᶠ i : ℕ in atTop, g₂ i ≤ m₂*i ∧
      good u T p₁ q₁ (MixedWindow.weight γ P q₁) (-γ-2) C
        (amount γ δ q₁ (densityFactor b γ Q K)) (timeFactor b Q K/2)
        (span b γ Q K) (2^(g₂ i)) := by
  obtain ⟨P₂⟩ := RightPeak.powers S.soft hb.exponent.1 rfl (by linarith only [hc])
  have hH := lagFactor_pos b ha hk.positive
  have hd' := span_pos b ha hk.positive
  have hη := (factors b ha hk.positive).1
  have h₁ := amount_pos γ q₁ h.positive hη
  have hf := tendsto_atTop_mono hg.starts (tendsto_pow_atTop_atTop_of_one_lt hW)
  have hh := range hl hb hr ha hk h hP he hq hG hd hq'
  filter_upwards [eventually_ge_atTop 1,hf.eventually hh,
    hf.eventually (LossWindow.escape hl hb P₂ ht.le hH hC Q),
    hf.eventually (grow S.soft ha (span b γ Q K/T))] with i hi he' he'' hB'
  let X := size G₀ W₀ Q i
  let B := frequency γ Q X (F₂ i)
  have hW' := one_pos.trans hW
  have hM := (one_le_pow₀ hW.le).trans (hg.starts i)
  have hM' := one_pos.trans_le hM
  have hx := hg.sizes i
  have hx' := one_pos.trans_le hx
  have hB : 0 < B := frequency_pos hx' hM' _ _
  have hs : 0 ≤ T-span b γ Q K/B := sub_nonneg.mpr ((div_le_iff₀ hB).mpr
    (((div_le_iff₀ ht).mp (hB' X hx)).trans_eq (mul_comm _ _)))
  have h₃ := hg.fails i
  have h₄ := hg.bounds i
  refine ⟨(pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    (h₄.1.trans (hm i hi _ hM' (he' _ (by positivity) X hx rfl T hs h₃))),?_⟩
  refine round hl hs hC hB (by linarith only [hp]) (weight_nonnegative hP hstop) hq₁
    P₂.pos h₁ hd' (by positivity) h₄.1 h₄.2 rfl
    (contribution hl hb hr ha hk h hP he hx hM rfl rfl hp hscale hstop rfl hs h₃.1 le_rfl ?_)
  obtain ⟨_,t,hy,he₀,h₅⟩ := h₃.1
  rw [current_edge hx' hM'] at he₀
  exact (he'' X hx' t ⟨hy.1,hy.2.le⟩ (by linarith only [he₀]) h₅).trans (half_lt_self hM')

end FrequentWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
