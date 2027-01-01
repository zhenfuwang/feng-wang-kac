import FengWangKac.BoltzmannLocalFisherGradient

/-! # Transfer local Fisher budgets on separate subsequences to the limit -/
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
namespace LocalFisher
open LocalMass.Interior CriticalBand Sharp.Rosenthal Appendix.Regularized
open RibbonPatch LossWindow Superlevel
variable {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}

/-- Local Fisher control may hold on a different subsequence for each ball. -/
def Budget (S : Scheme b γ f) (φ : ℕ → ℕ) (t κ X : ℝ) :=
  ∀ R > (0:ℝ), ∀ x : Velocity, ∃ᶠ n in atTop,
    (∫ v in closedBall x R, energyDensity (amplitude (S.path (φ n) t)) v) ≤ X*R^(κ-2)

theorem Budget.increment (hl : S.Limit φ u) (ht : 0 ≤ t)
    (h : Budget S φ t κ X) : Increment (u t) κ 2 (X*2^(κ-2)) := by
  intro R hR x z hz
  refine expected_frequently (V := fun n => squareGap (S.path (φ n) t) z)
    (fun n => ?_) (fun _ => ae_of_all _ (fun _ => sq_nonneg _)) ?_ ?_
  · obtain ⟨_,_,_,_,_,hs⟩ := S.slice (φ n) ht
    exact (LossWindow.translation hs (S.information _ ht) z).integrable.integrableOn
  · have hp := hl.pointwise t ht
    apply ae_restrict_of_ae
    filter_upwards [hp,(measurePreserving_add_right volume (-z)).quasiMeasurePreserving.ae hp]
      with v hv hw
    simp only [← sub_eq_add_neg] at hw
    exact (hw.sqrt.sub hv.sqrt).pow 2
  refine (h (2*R) (by positivity) x).mono fun n hn => ?_
  obtain ⟨_,_,_,_,_,hs⟩ := S.slice (φ n) ht
  refine (local_translation hs hz hn).le.trans_eq ?_
  rw [Real.mul_rpow (by norm_num) hR.le,Real.rpow_two]
  ring

theorem Budget.thin (hl : S.Limit φ u) (hs : 0 ≤ s) (hk : κ ∈ Ico (2:ℝ) 3)
    (hx : 0 ≤ X) (h : ∀ᵐ t ∂volume.restrict (Ioc s T), Budget S φ t κ X) :
    Thin u s T κ := by
  refine LocalFisher.thin (X := X*2^(κ-2)) (α := 2) hl hs hk
    (by linarith [hk.2]) (by positivity) ?_
  filter_upwards [h,ae_restrict_mem measurableSet_Ioc] with t ht ht'
  exact ht.increment hl (hs.trans ht'.1.le)

end LocalFisher
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
