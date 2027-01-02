import FengWangKac.BoltzmannFisherRateMass

/-! # Two spatial scales for high density on plates outside a time exceptional set -/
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
namespace FisherRate
open LocalMass.Interior CriticalBand Sharp.Rosenthal
open LocalFisher LossWindow CapMass
open Appendix.Regularized

open RibbonPatch Superlevel

/-- The exceptional time set depends on the radius. Its measure is a
small multiple of the natural time scale. -/
def Often (u : ℝ → Velocity → ℝ) (s T κ ν : ℝ) :=
  ∀ δ > (0:ℝ), ∀ η > (0:ℝ), ∀ ε > (0:ℝ), ∃ J ≥ (1:ℝ), ∀ r > (0:ℝ),
    ∃ E : Set ℝ, MeasurableSet E ∧ volume E ≠ ⊤ ∧ volume.real E ≤ ε*r^ν ∧
      ∀ t ∈ Ioo s T, t ∉ E → Level (u t) κ δ η J r

theorem level (hl : S.Limit φ u) (hs : 0 ≤ s)
    (hm : CriticalBand.Mass (u t) κ K)
    (ht : t ∈ Ioo s T) (hH : 0 < H) (hr : 0 < r)
    (hd : 0 < δ) (hδ : LocalFisher.amount H K κ ≤ δ)
    (h : t ∉ jumps u s T (H*r) L ((η*H^2/(8*H^κ)*L^2)*(H*r)^κ)) :
    Level (u t) κ δ η (H*L/2) r := by
  intro x e
  have hf := hm.density
  refine (setIntegral_mono_set
    (excess_int hf (by positivity : 0 ≤ δ*r^(κ-3))).integrableOn (ae_of_all _ (excess_nn _ _))
    (show plate x e (H*L/2) r ⊆ closedBall x (2*(H*L/2)*r) from inter_subset_left).eventuallyLE).trans ?_
  rw [show 2*(H*L/2)*r = L*(H*r) by ring]
  have hv := mul_pos hH hr
  have he (z : Velocity) (hz : ‖z‖ ≤ H*r) :
      Expected (volume.restrict (closedBall x (L*(H*r)))) (squareGap (u t) z)
        ((η*H^2/(8*H^κ)*L^2)*(H*r)^κ) :=
    ⟨(LossWindow.root_limit hl (hs.trans ht.1.le) z).integrable.integrableOn,
      le_of_not_gt fun hg => h ⟨ht,x,z,hz,hg⟩⟩
  refine (excess_local hf hv he (M := δ*r^(κ-3)) (fun v =>
    (hm.ball _ hv v).trans ?_)).trans_eq ?_
  · rw [LocalFisher.threshold hH hr]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hδ (by positivity)) zero_le_two) (by positivity)
  rw [Real.mul_rpow hH.le hr.le]
  field_simp
  ring

end FisherRate
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
