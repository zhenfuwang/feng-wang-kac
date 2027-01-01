import FengWangKac.BoltzmannTruncatedWindowLayers

/-! # From a large mixed distribution to a lower bound for any rate envelope -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace TruncatedWindow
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
open FrequentWindow
variable {Z₂ : ℝ → ℝ} {q₂ : ℝ}

structure Envelope (u : ℝ → Velocity → ℝ) (U T p₁ q₁ w₀ : ℝ) (Z₂ : ℝ → ℝ) : Prop where
  meas : Measurable Z₂
  nn : ∀ t, 0 ≤ Z₂ t
  bound : ∀ᵐ t ∂volume.restrict (Ioc U T), ∀ M ≥ (1:ℝ),
    M^p₁*volume.real (MixedWindow.high (u t) (w₀/p₁) M) ≤ (Z₂ t)^q₁

theorem layer_lower (hz : Envelope u U T p₁ q₁ w₀ Z₂)
    (hδ : 0 < δ) (hk : δ^q₁ ≤ K) (hq : 0 < q₁) (ha : 0 < A)
    (hu : U ≤ T-D/(2:ℝ)^i) (h : good u T p₁ q₁ w₀ A 1 K c D (2^i)) :
    δ*c ≤ (∫ t in Ioc U T, layer Z₂ δ i t) := by
  let E := MixedWindow.large u (T-D/(2:ℝ)^i) T p₁ q₁ w₀ A 1 K (2^i)
  let L := Ioc U T ∩ {t | δ*2^i ≤ Z₂ t}
  have hs : E ≤ᵐ[volume] L := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hz.bound] with t ht he
    obtain ⟨hy,M,hM,hh⟩ := he
    have h₁ : t ∈ Ioc U T := ⟨hu.trans_lt hy.1,hy.2⟩
    rw [one_mul] at hM
    have h₂ : 1 ≤ ((2:ℝ)^i)^(1/A) := (Real.one_le_rpow (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (one_div_pos.mpr ha).le)
    have h₃ := (hh.trans_le (ht h₁ M (h₂.trans hM.le))).le
    refine ⟨h₁,(Real.rpow_le_rpow_iff (by positivity : 0 ≤ δ*2^i) (hz.nn t) hq).mp ?_⟩
    rw [Real.mul_rpow hδ.le (by positivity)]
    exact (mul_le_mul_of_nonneg_right hk (by positivity)).trans h₃
  have hv : volume.real E ≤ volume.real L := ENNReal.toReal_mono
    (measure_ne_top_of_subset inter_subset_left measure_Ioc_lt_top.ne) (measure_mono_ae hs)
  rw [integral_layer hz.meas,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (h.le.trans (mul_le_mul_of_nonneg_left hv (by positivity))) hδ.le

end TruncatedWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
