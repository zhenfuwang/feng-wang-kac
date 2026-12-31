import FengWangKac.BoltzmannRightPeakMargin
import FengWangKac.BoltzmannRightPeakFatou

/-! # Passing the integrated velocity mismatch to the limiting path -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RightPeak

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : Powers γ ν₀ A}

open Fisher

theorem smooth_charge (S : Scheme b γ f) (ht : 0 ≤ t) (n : ℕ) :
    charge (S.law n) (exponent γ n) (S.path n t) = ENNReal.ofReal (gapLoss S n t) := by
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular n t ht
  have hs := hu.slice t (right_mem_Icc.mpr ht)
  exact (ofReal_integral_eq_lintegral_ofReal
    (Mismatch.integrable hs (S.first_law n).folded (S.kinetic n) 1)
    (ae_of_all _ (remainder_nonneg hs.density 1))).symm

theorem paid (hl : S.Limit φ u) (hf : ∀ t ≥ 0, PositiveDensity (u t))
    (h : Margin S κ) (hk : 0 < κ) (hT : 0 ≤ T) :
    (∫⁻ t in Ioc 0 T, charge b γ (u t)) ≤ ENNReal.ofReal (2*information f/κ) := by
  have hi (n : ℕ) : IntegrableOn (gapLoss S n) (Ioc 0 T) :=
    (loss_continuous S hT n).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine le_trans ?_ ((lintegral_liminf_le' (fun n =>
    (hi (φ n)).aestronglyMeasurable.aemeasurable.ennreal_ofReal)).trans
    (liminf_le_of_frequently_le (Eventually.frequently ?_)))
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have he := charge_lower hl ht.1.le (hf t ht.1.le)
    simp_rw [smooth_charge S ht.1.le] at he
    exact he
  · filter_upwards [hl.strict.tendsto_atTop.eventually (h.pay hk hT)] with n hn
    have hn' : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] gapLoss S (φ n) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      obtain ⟨_,_,_,_,_,hu⟩ := S.regular (φ n) T hT
      exact Mismatch.diss_nonneg _ _ (hu.slice t (Ioc_subset_Icc_self ht)).density
    exact (ofReal_integral_eq_lintegral_ofReal (hi (φ n)) hn').symm.le.trans
      (ENNReal.ofReal_le_ofReal hn)

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
