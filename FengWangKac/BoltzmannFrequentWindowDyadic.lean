import FengWangKac.BoltzmannFrequentWindowRemote

/-! # Lower bounds on a full dyadic window at a detected scale -/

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

def good (u : ℝ → Velocity → ℝ) (T p₁ q₁ w₀ A C K c D B : ℝ) :=
  c < B*volume.real (MixedWindow.large u (T-D/B) T p₁ q₁ w₀ A C K B)

theorem round (hl : S.Limit φ u) (hs : 0 ≤ s) (hC : 0 < C) (hB : 0 < B)
    (hp : 0 < p₁) (hw : 0 ≤ w₀) (hq : 0 ≤ q₁) (ha : 0 < A)
    (hk : 0 < K) (hd : 0 < D)
    (hR : 0 < R) (hRB : R ≤ B) (hR' : B < 2*R)
    (he : s = T-D/B)
    (h : c < B*volume.real (MixedWindow.events u s T p₁ q₁ w₀ A C K B)) :
    good u T p₁ q₁ w₀ A C K (c/2) D R := by
  have hu : T-D/R ≤ s := by rw [he]; gcongr
  have hi : MixedWindow.events u s T p₁ q₁ w₀ A C K B ⊆
      MixedWindow.large u (T-D/R) T p₁ q₁ w₀ A C K R := by
    intro t ht
    obtain ⟨⟨ht₁,ht₂⟩,M,hM,h⟩ := enlargement hl hs hC hB hp hw q₁ A K T ht
    refine ⟨⟨hu.trans_lt ht₁,ht₂⟩,M,lt_of_le_of_lt ?_ hM,lt_of_le_of_lt ?_ h⟩
    · gcongr
    gcongr
  have hv := measureReal_mono (μ := volume) hi (measure_ne_top_of_subset inter_subset_left measure_Ioc_lt_top.ne)
  unfold good
  rw [div_lt_iff₀ zero_lt_two,mul_comm _ (2:ℝ),← mul_assoc]
  exact h.trans_le (mul_le_mul hR'.le hv ENNReal.toReal_nonneg (by positivity))

end FrequentWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
