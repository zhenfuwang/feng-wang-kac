import FengWangKac.BoltzmannAdaptiveMean
import FengWangKac.BoltzmannLossWindowGlobal

/-! # A bounded critical-stage profile on any shortened window controls the terminal mean -/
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

theorem rescale (hm : 0 < M) (he : P*(3+γ+ν₀) = 3) (hk : κ = -γ-ν₀) :
    (M^(κ-3))^(BalanceTail.exponent γ P) = (M^ν₀)⁻¹ ∧
    (M^(κ-3))^(1-P) = M^κ := by
  rw [← Real.rpow_mul hm.le,← Real.rpow_mul hm.le,← Real.rpow_neg hm.le,
    CriticalWindow.exponent_eq he,hk]
  constructor
  · congr 1
    linarith only [congrArg (ν₀*·) he]
  congr 1
  linarith only [he]

theorem bounded (hl : S.Limit φ u) (hT : 0 < T) (hν : 0 < ν₀)
    (he : P*(3+γ+ν₀) = 3) (hH : 0 < H)
    (hh : ∀ M > (0:ℝ), ∀ t ∈ Ico (0:ℝ) T, edge T γ P H M ≤ t →
      tail M (u t) ≤ X*M^(1-P)) :
    BoundedMean u (-γ-ν₀) ν₀ T := by
  let κ := -γ-ν₀
  have hu : κ < 3 := by unfold κ; linarith [S.soft.1]
  obtain ⟨a,ha,ha'⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_rpow_atTop hν).eventually (eventually_ge_atTop (1/H)))).exists
  have hp := zero_lt_one.trans_le ha
  refine ⟨X*a^κ,?_⟩
  filter_upwards [self_mem_nhdsWithin,(LocalMass.Kato.InteriorTrace.CriticalBand.shrink hν).eventually
    (eventually_mem_set.mpr (Ioc_mem_nhdsGT hT))] with r hr hr'
  have hr₀ := mem_Ioi.mp hr
  have hs := sub_nonneg.mpr hr'.2
  let M := (a*r)^(κ-3)
  have hm : 0 < M := by unfold M; positivity
  have hM : M ≤ r^(κ-3) := Real.rpow_le_rpow_of_nonpos hr₀
    (le_mul_of_one_le_left hr₀.le ha) (by linarith)
  obtain ⟨h₁,h₂⟩ := rescale (mul_pos hp hr₀) he (show κ = -γ-ν₀ from rfl)
  have h₃ : edge T γ P H M ≤ T-r^ν₀ := by
    unfold edge M
    rw [h₁,div_inv_eq_mul,Real.mul_rpow hp.le hr₀.le,← mul_assoc]
    exact sub_le_sub_left (le_mul_of_one_le_left (by positivity)
      ((div_le_iff₀' hH).mp ha')) _
  have hi := LocalMass.Kato.InteriorTrace.CriticalBand.Adaptive.excess_int hl hs
    (show 0 < r^(κ-3) by positivity) T
  have h₄ : ∀ᵐ t ∂volume.restrict (Ioc (T-r^ν₀) T),
      tail (r^(κ-3)) (u t) ≤ X*(a*r)^κ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (μ := volume) (show ∀ᵐ z ∂volume, z ≠ T by rw [ae_iff]; simp)] with t ht hn
    exact (tail_mono (hl.density t (hs.trans ht.1.le)) hm hM).trans
      ((hh M hm t ⟨hs.trans ht.1.le,ht.2.lt_of_ne hn⟩ (h₃.trans ht.1.le)).trans_eq
        (congrArg (X*·) h₂))
  have h₅ := integral_mono_ae hi
    (integrableOn_const (C := X*(a*r)^κ) measure_Ioc_lt_top.ne) h₄
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le
    (sub_le_self _ (by positivity)),sub_sub_cancel,Real.mul_rpow hp.le hr₀.le] at h₅
  unfold mean
  rw [div_le_iff₀ (by positivity),Real.rpow_add hr₀]
  exact h₅.trans_eq (by unfold κ; ring)

end Critical
end LossWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
