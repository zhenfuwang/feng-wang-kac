import FengWangKac.BoltzmannFreeConeMotion
import FengWangKac.BoltzmannLogMorreyWeights

/-! # A one-sided time increment bound at a fixed radius -/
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
namespace FreeCone
open FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}


variable {u₁ : ℝ → Velocity → ℝ} {V₂ J₂ P₂ ρ₃ k₀ j₀ b₃ ε₄ : ℝ}

theorem change (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Charges b ν₀ G) (hu : ν₀ < 1)
    (hr : 0 < r) (he : κ = -(γ+ν₀)) (hk : 0 < κ) (ha : 6*(α+α) = ν₀)
    (hs : 16^6*r ≤ 1) (hW : 1 ≤ W) (hs₀ : 0 ≤ s) (hst : s ≤ t)
    (hP : ∀ a ∈ Icc s t, CapMass.Growth (u a) (2*r) (W*r^(-α)) (κ+α)) :
    CapMass.path u r t - CapMass.path u r s ≤
      (t-s)*(speed γ G κ α*W^2*r^κ/r^ν₀) := by
  have hr' : r ≤ 1 := by linarith
  have h₀ := (path_lip hl hr hr').mono (show Icc s t ⊆ Ici 0 from fun a h => hs₀.trans h.1)
  obtain ⟨hi,hh⟩ := integral_derivative_ae hst h₀ (lip_deriv h₀)
  rw [intervalIntegral.integral_of_le hst] at hh
  have h₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp hi
  have h₂ : IntegrableOn (fun _ => speed γ G κ α*W^2*r^κ/r^ν₀) (Ioc s t) :=
    integrableOn_const measure_Ioc_lt_top.ne
  rw [← hh]
  refine (integral_mono_ae h₁ h₂ ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_mono (Measure.restrict_mono
      (show Ioc s t ⊆ Ioi 0 from fun _ h => hs₀.trans_lt h.1) le_rfl)
      (path_ae hl hb hu hr hr')] with a hat hd
    obtain ⟨x,hx,hx'⟩ := hd
    have ht := hs₀.trans hat.1.le
    rw [hx',le_div_iff₀' (by positivity : 0 < r^ν₀)]
    exact speed_bound hg hu hb.exponent.1 S.soft (hl.density _ ht) hr hx he hk ha hs hW
      (hP a (Ioc_subset_Icc_self hat)) (CapMass.test_int hl hb hu ht hr x)
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hst,smul_eq_mul]

end FreeCone
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
