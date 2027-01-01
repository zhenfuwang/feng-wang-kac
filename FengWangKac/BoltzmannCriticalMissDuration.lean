import FengWangKac.BoltzmannCriticalMissIntervals

/-! # Divergence of the unweighted mixed weak bound at singular times -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LossWindow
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
open HighTail (Weak)
namespace Critical
open LocalMass.Kato.InteriorTrace.CriticalBand.Adaptive
variable {p₁ q₁ w₀ ε₁ ε₂ κ₀ η₀ η₁ z₂ d₃ A₁ B₀ D₃ r₁ r₂ ι₀ θ₀ : ℝ}

theorem large_rescale (hd : 0 < d) (hr : 0 < R) (u : ℝ → Velocity → ℝ)
    (U T p q A C F₀ : ℝ) :
    MixedWindow.large u U T p q 0 A (C*d^(1/A)) (F₀*d^q) R =
    MixedWindow.large u U T p q 0 A C F₀ (d*R) := by
  unfold MixedWindow.large
  simp only [Real.mul_rpow hd.le hr.le,mul_assoc]

theorem diverge (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) (hs : ¬ BoundedMean u (-γ-ν₀) ν₀ T)
    (hp : 3 ≤ P) (he : P*(3+γ+ν₀) = 3) (ha : 0 < BalanceTail.exponent γ P)
    (hk : Prices γ P (Fisher.information f) K)
    (hp₁ : 2 ≤ p₁) (hscale : q₁*ν₀ = p₁*(3+γ+ν₀)-3) (hstop : q₁*index γ < 1)
    (hu : U < T) (hC : 0 < C) (F₀ Z : ℝ) :
    ∃ᶠ B : ℝ in atTop, Z < B*volume.real
      (MixedWindow.large u U T p₁ q₁ 0 (-γ-2) C F₀ B) := by
  have hc' := length_pos b ha hk.positive one_pos
  obtain ⟨d,h⟩ := exists_gt (max 0 (Z/length b γ P K 1))
  obtain ⟨hd,hd'⟩ := max_lt_iff.mp h
  have hh := intervals hl hb hc ht hs hp he ha hk hp₁ hscale hstop hu
    (show 0 < C*d^(1/(-γ-2)) by positivity) (F₀*d^q₁)
  apply frequently_atTop.mpr
  intro N
  obtain ⟨R,⟨t,_,hv⟩,hr,hr'⟩ := (hh.and_eventually ((eventually_gt_atTop 0).and
    (eventually_ge_atTop (N/d)))).exists
  refine ⟨d*R,(div_le_iff₀' hd).mp hr',?_⟩
  rw [large_rescale hd hr] at hv
  have hh' := measureReal_mono (μ := volume) hv
    (measure_ne_top_of_subset inter_subset_left measure_Ioc_lt_top.ne)
  rw [Real.volume_real_Icc_of_le (sub_le_self _ (by positivity)),sub_sub_cancel] at hh'
  rw [mul_assoc]
  exact ((div_lt_iff₀ hc').mp hd').trans_le
    (mul_le_mul_of_nonneg_left ((div_le_iff₀' hr).mp hh') hd.le)

end Critical
end LossWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
