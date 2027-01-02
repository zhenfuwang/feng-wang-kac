import FengWangKac.BoltzmannAngularPressureReturn

/-! # Averaging the gain with the weight of the exterior critical potential -/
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
namespace AngularPressure
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}

def Combined (f : Velocity → ℝ) (x : Velocity) (κ L J r η B : ℝ) : Prop :=
  Expected volume (fun w => outer f x κ (L*r) w * Transverse.sectionMass f x J r w)
    ((η*J^2 * (∫ w, outer f x κ (L*r) w) + B)*r^κ)

def charge (D J ν₀ : ℝ) := J^(-ν₀)*(D*512/J^2)

theorem charge_nn (hD : 0 < D) (hJ : 1 ≤ J) (ν₀ : ℝ) : 0 ≤ charge D J ν₀ :=
  by unfold charge; positivity

theorem rearrange (hD : 0 < D) (hJ : 1 ≤ J) (hr : 0 < r)
    (hξ : ξ = bandFloor l ν₀*ε/2) (h : F - J^(-ν₀)*ξ ≤ -c) (hp : 0 ≤ P)
    (ht : W ≤ (ξ/(D*512)*J^2 * P + B)*r^κ) :
    (F-J^(-ν₀)*(bandFloor l ν₀*ε))*r^κ * P + charge D J ν₀ * W ≤
      (-c*r^κ)*P + charge D J ν₀*B*r^κ := by
  have he : charge D J ν₀ * (ξ/(D*512)*J^2) = J^(-ν₀)*ξ := by
    unfold charge
    field_simp
  have hh := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ r^κ*P)
  have h₁ := mul_le_mul_of_nonneg_left ht (charge_nn hD hJ ν₀)
  rw [← mul_assoc, mul_add,← mul_assoc, he] at h₁
  linarith only [hh,h₁,congrArg (fun z => J^(-ν₀)*z*r^κ*P) hξ]

theorem restricted (he : κ = -(γ+ν₀)) (hw : Combined f x κ L J r η B) :
    Expected (volume.restrict (closedBall x (L*r))ᶜ)
      (fun w => ‖x-w‖^(γ+ν₀)*f w * Transverse.sectionMass f x J r w)
      ((η*J^2 * (∫ w, outer f x κ (L*r) w) + B)*r^κ) := by
  let S := (closedBall x (L*r))ᶜ
  have hs : MeasurableSet S := measurableSet_closedBall.compl
  have h₀ : (fun w => outer f x κ (L*r) w * Transverse.sectionMass f x J r w) =
      S.indicator (fun w => ‖x-w‖^(γ+ν₀)*f w * Transverse.sectionMass f x J r w) := by
    funext w
    change S.indicator (LocalMass.Interior.kernel f x κ) w * _ = _
    by_cases hu : w ∈ S
    · rw [indicator_of_mem hu,indicator_of_mem hu,LocalMass.Interior.kernel,
        he,neg_neg,norm_sub_rev x,mul_comm (f w)]
    rw [indicator_of_notMem hu,indicator_of_notMem hu,zero_mul]
  unfold Combined at hw
  rw [h₀] at hw
  exact ⟨(integrable_indicator_iff hs).mp hw.integrable,(integral_indicator hs).symm.trans_le hw.le⟩

end AngularPressure
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
