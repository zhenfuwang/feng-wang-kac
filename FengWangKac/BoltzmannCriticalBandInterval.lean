import FengWangKac.BoltzmannCriticalBandRate

/-! # Time integration for both orders of the endpoints -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
namespace CriticalBand
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
open LocalMass.Interior

open scoped NNReal

theorem forward {Y : ℝ → ℝ} {k : ℝ≥0} (hst : s ≤ T)
    (hy : LipschitzOnWith k Y (Icc s T))
    (hd : ∀ᵐ t ∂volume.restrict (Ioc s T), deriv Y t ≤ D) :
    Y T ≤ Y s + D*(T-s) := by
  obtain ⟨hi,he⟩ := integral_derivative_ae hst hy (lip_deriv hy)
  rw [intervalIntegral.integral_of_le hst] at he
  have h := integral_mono_ae
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp hi)
    (integrableOn_const (C := D) measure_Ioc_lt_top.ne) hd
  simp only [he,setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hst] at h
  linarith only [h]

theorem either {Y : ℝ → ℝ} {k : ℝ≥0} (hy : LipschitzOnWith k Y (Icc s T))
    (hD : 0 ≤ D) (hd : ∀ᵐ t ∂volume.restrict (Ioc s T), |deriv Y t| ≤ D)
    (ha : a ∈ Icc s T) (hb : B ∈ Icc s T) :
    Y a ≤ Y B + D*(T-s) := by
  rcases le_total B a with h|h
  · refine le_trans (forward h (hy.mono (Icc_subset_Icc hb.1 ha.2)) ?_)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub ha.2 hb.1) hD))
    filter_upwards [ae_mono (Measure.restrict_mono (Ioc_subset_Ioc hb.1 ha.2) le_rfl)
      hd] with t ht
    exact (le_abs_self _).trans ht
  · refine le_trans (CapMass.backward_step h (hy.mono (Icc_subset_Icc ha.1 hb.2)) ?_)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub hb.2 ha.1) hD))
    filter_upwards [ae_mono (Measure.restrict_mono (Ioc_subset_Ioc ha.1 hb.2) le_rfl)
      hd] with t ht
    exact (neg_le_abs _).trans ht

theorem decreasing (hf : Density f) (hk : 0 < κ) (hr : 0 < r) (ha : r ≤ a) (y : Velocity) :
    pressure f a κ y ≤ pressure f r κ y := by
  refine integral_mono (cut_int hf hk (hr.trans_le ha) y) (cut_int hf hk hr y) ?_
  intro v
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    (hr.trans_le (le_max_left _ _)) (max_le_max ha le_rfl) (by linarith : -κ ≤ 0))
      (hf.nonneg v)

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
