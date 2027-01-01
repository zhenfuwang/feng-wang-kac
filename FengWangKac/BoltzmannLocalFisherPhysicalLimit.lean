import FengWangKac.BoltzmannLocalFisherJensen

/-! # Lower semicontinuity of the physical Fisher energy on a ball -/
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
open Sharp.Sobolev Comparison.GradientChaos
variable {G₃ : Velocity → Velocity}

theorem lower_ball (hl : S.Limit φ u) (ht : 0 ≤ t) (hg : SobolevSlice (u t) G₃)
    (hh : ∃ᶠ n in atTop, (∫ v in closedBall x R,
        energyDensity (amplitude (S.path (φ n) t)) v) ≤ B) :
    (∫ v in closedBall x R, field G₃ v) ≤ 4*B := by
  let E := closedBall x R
  let χ := E.indicator (fun _ => (1:ℝ))
  have hm : Measurable χ := measurable_const.indicator measurableSet_closedBall
  have hc (v) : |χ v| ≤ 1 := by by_cases hv : v ∈ E <;> simp [χ,hv]
  have ha : Scalar volume (fun _ => χ) χ 1 :=
    ⟨fun _ => hm,hm,fun _ => hc,hc,ae_of_all _ fun _ => tendsto_const_nhds⟩
  let L := (atTop : Filter ℕ) ⊓ principal {n | (∫ v in closedBall x R,
        energyDensity (amplitude (S.path (φ n) t)) v) ≤ B}
  haveI : L.NeBot := frequently_iff_neBot.mp hh
  let 𝒰 := Ultrafilter.of L
  have hu : (𝒰 : Filter ℕ) ≤ atTop := (Ultrafilter.of_le L).trans inf_le_left
  have hv : ∀ᶠ n in (𝒰 : Filter ℕ), (∫ v in closedBall x R,
      energyDensity (amplitude (S.path (φ n) t)) v) ≤ B :=
    le_principal_iff.mp ((Ultrafilter.of_le L).trans inf_le_right)
  have he (F : Velocity → Velocity) :
      (∫ v, ‖(χ • F) v‖^2) = ∫ v in closedBall x R, field F v := by
    rw [← integral_indicator measurableSet_closedBall]
    exact integral_congr_ae (ae_of_all _ fun v => by
      by_cases hv' : v ∈ closedBall x R <;> simp [χ,E,hv',field])
  rw [← he G₃]
  apply ((hl.weak_gradient ht hg hu).scale hu ha).lower
  filter_upwards [hv] with n hn
  obtain ⟨_,_,_,_,_,hs⟩ := S.slice (φ n) ht
  rw [he]
  change (∫ v in closedBall x R, ‖halfGradient (S.path (φ n) t) v‖^2) ≤ _
  simp_rw [half_square hs,integral_const_mul]
  exact mul_le_mul_of_nonneg_left hn (by norm_num)

end LocalFisher
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
