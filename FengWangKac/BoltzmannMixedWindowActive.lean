import FengWangKac.BoltzmannMixedWindowScaling

/-! # Every high exterior time gives a large weighted distribution value -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace MixedWindow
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
variable {J₀ J₁ H₄ H₅ M₀ ε₀ : ℝ}
open LossWindow CriticalWindow
variable {p₁ q₁ w₀ ε₁ ε₂ κ₀ η₀ η₁ : ℝ}

def events (u : ℝ → Velocity → ℝ) (U T p₁ q₁ w₀ A C K B : ℝ) :=
  Ioc U T ∩ {t | ∃ M > C*B^(1/A), ∃ V ≥ (1:ℝ),
    K*B^q₁ < M^p₁*volume.real (region M V (u t))*V^w₀}

theorem strong (hP : 0 < P) (he : P*(3+γ+ν₀) = 3)
    (hscale : q₁*ν₀ = p₁*(3+γ+ν₀)-3) (hstop : q₁*index γ ≤ 1)
    (hX : 0 < X) (hM : 0 < M) (hδ : 0 < δ) (hη : 0 < η)
    (hz : z = X*M^(P-Q)) (hB : B = LossWindow.frequency γ Q X M)
    (hV : V₀ = CriticalWindow.speed δ z P)
    (hh : η*(X*M^(1-Q)) < CriticalTail.remainder M V₀ g) :
    2*(amount γ δ q₁ η*B^q₁) <
      M^(p₁-1)*CriticalTail.remainder M V₀ g * V₀^(weight γ P q₁) := by
  have hz' : 0 < z := hz.symm ▸ (by positivity : 0 < X*M^(P-Q))
  have hv : 0 < V₀ := hV.symm ▸ one_pos.trans_le (speed_one hδ hz' hP)
  have hr : 0 < B := hB.symm ▸ frequency_pos hX hM _ _
  have ha := speed_weight hδ hz' hP hstop
  rw [← hV] at ha
  calc
    _ = η*B^q₁*δ^(1-q₁*index γ) := by unfold amount; ring
    _ ≤ η*B^q₁*(z^(1-q₁*index γ)*V₀^(weight γ P q₁)) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    _ = η*(B^q₁*z^(1-q₁*index γ))*V₀^(weight γ P q₁) := by ring
    _ = M^(p₁-1)*(η*(X*M^(1-Q)))*V₀^(weight γ P q₁) := by
      rw [← convert_scale hP he hscale hX hM hz hB]
      ring
    _ < _ := by gcongr

theorem subset (hl : S.Limit φ u) (hs : 0 ≤ s) (hu : U ≤ s)
    (hP : 0 < P) (he : P*(3+γ+ν₀) = 3) (hp : 2 ≤ p₁)
    (hscale : q₁*ν₀ = p₁*(3+γ+ν₀)-3) (hstop : q₁*index γ ≤ 1)
    (hX : 0 < X) (hM : 0 < M) (hδ : 0 < δ) (hη : 0 < η)
    (hz : z = X*M^(P-Q)) (hB : B = LossWindow.frequency γ Q X M)
    (hV : V₀ = CriticalWindow.speed δ z P) (hg : C*B^(1/A) < M) :
    activeTimes (CriticalWindow.exterior u M V₀) s T (η*(X*M^(1-Q))) ⊆
      events u U T p₁ q₁ (weight γ P q₁) A C (amount γ δ q₁ η) B := by
  rintro t ⟨ht,hh⟩
  have ht' := hs.trans ht.1.le
  have hz' : 0 < z := hz.symm ▸ (by positivity : 0 < X*M^(P-Q))
  have hv : 1 ≤ V₀ := hV.symm ▸ speed_one hδ hz' hP
  have hr : 0 < B := hB.symm ▸ frequency_pos hX hM _ _
  change η*(X*M^(1-Q)) < CriticalWindow.exterior u M V₀ t at hh
  rw [CriticalWindow.exterior,max_eq_right ht'] at hh
  have hd := strong hP he hscale hstop hX hM hδ hη hz hB hV hh
  obtain ⟨L,hL,h₁⟩ := witness (hl.density _ ht') hM hp hv
    (mul_pos (amount_pos γ q₁ hδ hη) (Real.rpow_pos_of_pos hr q₁)) _ hd
  exact ⟨⟨hu.trans_lt ht.1,ht.2⟩,L,hg.trans_le hL,V₀,hv,h₁⟩

end MixedWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
