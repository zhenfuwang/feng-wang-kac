import FengWangKac.BoltzmannCriticalBandWait

/-! # Persistence above a lower threshold and integration of intermittent damping -/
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
variable {j q θ₀ c₀ C₀ η₀ r₀ δ₀ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ Y₀ H₁ H₂ H₃ δ₁ : ℝ}
namespace AdaptiveFocus
open LocalMass.Interior CriticalBand CapMass

open scoped NNReal
variable {Y' : ℝ → ℝ} {k₀ : ℝ≥0} {S' : Set ℝ}

theorem persist (hv : LipschitzOnWith k₀ Y' (Icc s t)) (hd : 0 ≤ d)
    (he : ∀ᵐ a ∂volume.restrict (Ioc s t), Z ≤ Y' a → deriv Y' a ≤ d)
    (hi : Z+d*(t-s) < Y' t) :
    ∀ z ∈ Icc s t, Z ≤ Y' z := by
  let E := {a ∈ Icc s t | Y' a ≤ Z}
  intro z hz
  by_contra! h
  have hc : IsCompact E := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le hv.continuousOn continuousOn_const) (fun _ h => h.1)
  obtain ⟨a,h₁,h₂⟩ := hc.exists_isMaxOn ⟨z,hz,h.le⟩ continuous_id.continuousOn
  have hh : ∀ z ∈ Ioc a t, Z ≤ Y' z := by
    intro z hz
    exact le_of_not_gt fun ht => hz.1.not_ge (h₂
      (show z ∈ E from ⟨⟨h₁.1.1.trans hz.1.le,hz.2⟩,ht.le⟩))
  apply hi.not_ge
  refine (forward h₁.1.2 (hv.mono (Icc_subset_Icc h₁.1.1 le_rfl)) (D := d) ?_).trans
    (add_le_add h₁.2 (mul_le_mul_of_nonneg_left (sub_le_sub_left h₁.1.1 _) hd))
  filter_upwards [ae_mono (Measure.restrict_mono (Ioc_subset_Ioc h₁.1.1 le_rfl) le_rfl) he,
    ae_restrict_mem measurableSet_Ioc] with z hz hz'
  exact hz (hh z hz')

theorem integrate (hst : s ≤ t) (hv : LipschitzOnWith k₀ Y' (Icc s t))
    (hS : MeasurableSet S') (hi : S' ⊆ Ioc s t)
    (he : ∀ᵐ a ∂volume.restrict (Ioc s t), deriv Y' a ≤ d ∧
      (a ∈ S' → deriv Y' a ≤ d-D)) :
    Y' t - Y' s ≤ (t-s)*d - volume.real S' * D := by
  obtain ⟨h₀,h₁⟩ := integral_derivative_ae hst hv (lip_deriv hv)
  rw [intervalIntegral.integral_of_le hst] at h₁
  rw [← h₁]
  have h₂ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp h₀
  have h₃ : IntegrableOn (fun _ => d) (Ioc s t) := integrableOn_const measure_Ioc_lt_top.ne
  have h₄ : IntegrableOn (S'.indicator (fun _ => D)) (Ioc s t) :=
    (integrableOn_const measure_Ioc_lt_top.ne).indicator hS
  refine (integral_mono_ae h₂ (h₃.sub h₄) ?_).trans_eq ?_
  · filter_upwards [he] with a ha
    simp only [Pi.sub_apply]
    by_cases hx : a ∈ S'
    · rw [indicator_of_mem hx]; exact ha.2 hx
    rw [indicator_of_notMem hx,sub_zero]; exact ha.1
  simp only [Pi.sub_apply]
  rw [integral_sub h₃ h₄,setIntegral_indicator hS,inter_eq_self_of_subset_right hi,
    setIntegral_const,setIntegral_const,Real.volume_real_Ioc_of_le hst,smul_eq_mul,smul_eq_mul]

end AdaptiveFocus
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
