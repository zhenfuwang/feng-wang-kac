import FengWangKac.BoltzmannAdaptiveRates

/-! # An integrated barrier for a drift with exceptional times -/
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
namespace Adaptive
open Partial
variable {n₂ n₃ n₄ : ℕ} {β₀ γ₂ j₀ l₀ X₁ M₀ M₁ Y₁ Y₂ D₃ θ₁ θ₂ V₀ V₁ P₃ N₃ ε₁ ε₂ : ℝ}

open scoped NNReal
variable {Y₀' E₀' : ℝ → ℝ} {k₀ : ℝ≥0}

theorem integrated (hst : s ≤ t) (hy : LipschitzOnWith k₀ Y₀' (Icc s t))
    (hi : IntegrableOn E₀' (Ioc s t))
    (he : ∀ᵐ z ∂volume.restrict (Ioc s t), A * deriv Y₀' z + C ≤ B * E₀' z) :
    A*(Y₀' t-Y₀' s) + C*(t-s) ≤ B*(∫ z in Ioc s t, E₀' z) := by
  obtain ⟨h₀,h₁⟩ := integral_derivative_ae hst hy (lip_deriv hy)
  rw [intervalIntegral.integral_of_le hst] at h₁
  have h₂ := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp h₀).const_mul A
  have h₃ : IntegrableOn (fun _ => C) (Ioc s t) := integrableOn_const (C := C) (s := Ioc s t) measure_Ioc_lt_top.ne
  have h₄ := integral_mono_ae (h₂.add h₃) (hi.const_mul B) he
  simp only [Pi.add_apply] at h₄
  rw [integral_add h₂ h₃,integral_const_mul,h₁,setIntegral_const,smul_eq_mul,
    Real.volume_real_Ioc_of_le hst,integral_const_mul,mul_comm (t-s)] at h₄
  exact h₄

theorem barrier (hy : LipschitzOnWith k₀ Y₀' (Icc s t))
    (hi : IntegrableOn E₀' (Ioc s t)) (hE : ∀ z ∈ Ioc s t, 0 ≤ E₀' z)
    (ht : t-s = d*V) (hd : 0 < d) (hv : 0 < V) (hM : 0 < M)
    (hZ : 0 < Z) (hH : Z ≤ H) (hU : 0 ≤ U) (hdU : d*U ≤ Z)
    (h₀ : Y₀' s ≤ H) (h₁ : (∫ z in Ioc s t, E₀' z) ≤ M*(t-s)/2)
    (he : ∀ᵐ z ∂volume.restrict (Ioc s t), Z ≤ Y₀' z →
      V*deriv Y₀' z ≤ U ∧ (E₀' z ≤ M → V*deriv Y₀' z ≤ -(4*H/d))) :
    Y₀' t ≤ 2*Z := by
  have hpos : 0 < t-s := ht.symm ▸ mul_pos hd hv
  have hst := (sub_pos.mp hpos).le
  have hH' := hZ.trans_le hH
  let E := {z ∈ Icc s t | Y₀' z ≤ Z}
  by_cases h : E.Nonempty
  · have hc : IsCompact E := isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_le hy.continuousOn continuousOn_const) (fun _ h => h.1)
    obtain ⟨a,ha,hmax⟩ := hc.exists_isMaxOn h continuous_id.continuousOn
    refine (CriticalBand.forward ha.1.2 (hy.mono (Icc_subset_Icc ha.1.1 le_rfl))
      (D := U/V) ?_).trans ?_
    · filter_upwards [ae_mono (Measure.restrict_mono (Ioc_subset_Ioc ha.1.1 le_rfl) le_rfl) he,
        ae_restrict_mem measurableSet_Ioc] with z hz hz'
      have h₂ : Z ≤ Y₀' z := le_of_not_gt fun hw => hz'.1.not_ge (hmax
        (show z ∈ E from ⟨⟨ha.1.1.trans hz'.1.le,hz'.2⟩,hw.le⟩))
      exact (le_div_iff₀' hv).mpr (hz h₂).1
    have h₂ : U/V*(t-a) ≤ Z := by
      refine (mul_le_mul_of_nonneg_left (show t-a ≤ t-s by linarith [ha.1.1])
        (by positivity : 0 ≤ U/V)).trans ?_
      rw [ht,← mul_assoc,div_mul_eq_mul_div,div_mul_cancel₀ _ hv.ne',mul_comm]
      exact hdU
    linarith only [h₂,ha.2]
  have hh : ∀ᵐ z ∂volume.restrict (Ioc s t),
      (t-s)*M*deriv Y₀' z + 4*H*M ≤ 5*H*E₀' z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,he] with z hz hz'
    have h₂ := hz' (le_of_not_gt fun hw => h ⟨z,Ioc_subset_Icc_self hz,hw.le⟩)
    rw [ht]
    rcases le_total (E₀' z) M with hw|hw
    · have h₃ := mul_le_mul_of_nonneg_left (h₂.2 hw) hd.le
      rw [mul_neg,mul_div_cancel₀ _ hd.ne'] at h₃
      linarith only [mul_le_mul_of_nonneg_right h₃ hM.le,
        mul_nonneg hH'.le (hE z hz)]
    have h₃ := (mul_le_mul_of_nonneg_left h₂.1 hd.le).trans (hdU.trans hH)
    linarith only [mul_le_mul_of_nonneg_right h₃ hM.le,
      mul_le_mul_of_nonneg_left hw hH'.le]
  have h₂ := integrated hst hy hi hh
  apply le_of_mul_le_mul_left _ (mul_pos hpos hM)
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ hH'.le,
    mul_le_mul_of_nonneg_left h₀ (mul_pos hpos hM).le,
    mul_pos (mul_pos hpos hM) hH',mul_pos (mul_pos hpos hM) hZ]

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
