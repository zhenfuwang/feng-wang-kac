import FengWangKac.BoltzmannMassWindowsGlobal
import FengWangKac.BoltzmannAdaptiveComparison

/-! # Critical ball and pressure estimates above a selected radius -/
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
namespace FixedBall
open Fisher.LocalCap
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O : Orthogonal} {ζ σ' σ₁' σ₂' : Direction} {o z' : Velocity}
local notation "spd" => Boltzmann.speed
open MixedDensity FisherRate RibbonPatch Superlevel
open RadialPressure (MassTest)
open MassWindows
open CriticalBand.Adaptive (Growth)
open LocalFisher LossWindow Appendix.Regularized

theorem coarse (hf : Density f) (hr : 0 < r) (hu : κ ≤ 3)
    (hK : 1 ≤ K) (hc : ∀ R ≥ 2*r, CapMass.peak f R ≤ K*R^κ) :
    Adaptive.Growth f κ (1024*K) r := by
  refine ⟨hf,by linarith,?_⟩
  intro a ha x
  have ha' := hr.trans_le ha
  have hh := (setIntegral_mono_set hf.integrable.integrableOn (ae_of_all _ hf.nonneg)
    (Eventually.of_forall (closedBall_subset_closedBall (x:=x) (by linarith : a ≤ 2*a)))).trans
    ((peak_ball hf (by positivity : 0 < 2*a) x).trans (mul_le_mul_of_nonneg_left
      (hc (2*a) (by linarith)) (by norm_num)))
  refine hh.trans ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) ha'.le]
  have h₂ : (2:ℝ)^κ ≤ 8 := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    hu).trans_eq (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ K*a^κ by positivity)]

theorem increment (h : Adaptive.Growth f κ K r) (hk : 0 < κ) (hr : 0 < r) (y : Velocity) :
    pressure f r κ y - pressure f (2*r) κ y ≤ 2*K*(4:ℝ)^κ := by
  have hf := h.density
  have hr' : 0 < 4*r := by positivity
  have hi := (cut_int hf hk hr y).sub (cut_int hf hk (show 0 < 2*r by positivity) y)
  have hh := integral_mono hi (((CapMass.probe_cap hr').int hf y).const_mul (2*r^(-κ)))
    (cut_change hf hk hr y)
  simp only [Pi.sub_apply] at hh
  rw [integral_sub (cut_int hf hk hr y) (cut_int hf hk (show 0 < 2*r by positivity) y),
    integral_const_mul] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left
    ((h.above (show r ≤ 4*r by linarith)).cap hr' y) (by positivity)).trans_eq ?_)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hr.le,Real.rpow_neg hr.le]
  field_simp

end FixedBall
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
