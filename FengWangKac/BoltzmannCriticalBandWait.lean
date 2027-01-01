import FengWangKac.BoltzmannCriticalBandWindow

/-! # Forcing a high maximum below threshold by a uniform negative derivative -/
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

theorem wait {Y : ℝ → ℝ} {k₀ : ℝ≥0} (hst : s ≤ t)
    (hv : LipschitzOnWith k₀ Y (Icc s t)) (hd : 0 ≤ d)
    (he : ∀ᵐ a ∂volume.restrict (Ioc s t), Z ≤ Y a → deriv Y a ≤ -d)
    (hi : Y s ≤ Z+d*(t-s)) :
    Y t ≤ Z := by
  let E := {a ∈ Icc s t | Y a ≤ Z}
  by_cases h : E.Nonempty
  · have hc : IsCompact E := isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_le hv.continuousOn continuousOn_const) (fun _ h => h.1)
    obtain ⟨a,h₁,h₂⟩ := hc.exists_isMaxOn h (continuous_id.continuousOn)
    have hh : ∀ z ∈ Ioc a t, Z ≤ Y z := by
      intro z hz
      exact le_of_not_gt fun ht => hz.1.not_ge (h₂
        (show z ∈ E from ⟨⟨h₁.1.1.trans hz.1.le,hz.2⟩,ht.le⟩))
    refine (forward h₁.1.2 (hv.mono (Icc_subset_Icc h₁.1.1 le_rfl)) (D := -d) ?_).trans ?_
    · filter_upwards [ae_mono (Measure.restrict_mono (Ioc_subset_Ioc h₁.1.1 le_rfl) le_rfl) he,
        ae_restrict_mem measurableSet_Ioc] with z hz hz'
      exact hz (hh z hz')
    exact (add_le_of_nonpos_right
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) (sub_nonneg.mpr h₁.1.2))).trans h₁.2
  refine (forward hst hv (D := -d) ?_).trans (by linarith only [hi])
  filter_upwards [ae_restrict_mem measurableSet_Ioc,he] with z hz hh
  exact hh (le_of_not_gt fun ht => h ⟨z,Ioc_subset_Icc_self hz,ht.le⟩)

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
