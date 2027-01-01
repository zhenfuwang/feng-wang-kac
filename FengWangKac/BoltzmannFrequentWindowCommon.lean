import FengWangKac.BoltzmannFrequentWindowDetection

/-! # One linearly bounded sequence for every endpoint at a singular time -/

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

/-- All powers and all lower density cutoffs use the same sequence of dyadic indices. -/
theorem common (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2)
    (hP : 0 < P) (he : P*(3+γ+ν₀) = 3) :
    ∃ m₂ : ℕ, 0 < m₂ ∧ ∃ D₁ > (0:ℝ), ∃ c > (0:ℝ),
      ∃ k₁ : ℝ → ℝ, (∀ q, 0 < k₁ q) ∧ ∀ T > (0:ℝ), ¬ LocallyBounded u T →
      ∃ g₂ : ℕ → ℕ, StrictMono g₂ ∧
      ∀ p₁ q₁ : ℝ, 0 ≤ q₁ → 2 ≤ p₁ → q₁*ν₀ = p₁*(3+γ+ν₀)-3 → q₁*index γ ≤ 1 →
      ∀ C > (0:ℝ), ∀ᶠ i : ℕ in atTop, g₂ i ≤ m₂*i ∧
        good u T p₁ q₁ (MixedWindow.weight γ P q₁) (-γ-2) C (k₁ q₁) c D₁ (2^(g₂ i)) := by
  have hν := hb.exponent.1
  have h₁ : 3 < P := by linarith only [he,mul_lt_mul_of_pos_left hc hP]
  have h₂ : 0 < 3+γ+ν₀ := by linarith only [S.soft.1,hν]
  obtain ⟨Q,hq,hq',ha⟩ := CriticalTail.order S.soft hc hP he
    (show 0 < P*ν₀/3 by positivity)
  have hQ := he.symm.trans_lt (mul_lt_mul_of_pos_right hq h₂)
  obtain ⟨K,hk⟩ := prices γ Q (Fisher.information f) ha
  obtain ⟨R,_,hr⟩ := ready hl
  obtain ⟨L,δ,h⟩ := CriticalTail.choose b R (8*K) Q ν₀ hb.lower_pos hP
  obtain ⟨hη,ht'⟩ := factors b ha hk.positive
  obtain ⟨W₀,hW,hw⟩ := parameters S.soft (h₁.trans hq) 2
  obtain ⟨G₀,hG,hh⟩ := cubic_start hl hq'
  obtain ⟨d,hd,hq''⟩ := exists_gt (max 0 ((Q-3)/(Q-P))) |>.imp fun _ h => max_lt_iff.mp h
  obtain ⟨m₂,hm,hg⟩ := growth S.soft ha hG hW d
  refine ⟨m₂,hm,span b γ Q K,span_pos b ha hk.positive,timeFactor b Q K/2,half_pos ht',
    fun q => amount γ δ q (densityFactor b γ Q K),fun q => amount_pos γ q h.positive hη,?_⟩
  intro T ht hs
  obtain ⟨F₂,g₂,hf⟩ := grid hl hb hc ht hs (h₁.trans hq) hQ ha hk hW hG hw hh
    (lagFactor_pos b ha hk.positive)
  exact ⟨g₂,hf.strict,fun _ _ hs₁ hp hscale hstop _ hC =>
    detect hl hb hr ha hk hc ht h hP he hq' hW (one_pos.trans_le hG) hd
      ((div_lt_iff₀ (sub_pos.mpr hq)).mp hq'') hf hg hs₁ hp hscale hstop hC⟩

end FrequentWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
