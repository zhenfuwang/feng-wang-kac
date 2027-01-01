import FengWangKac.BoltzmannCriticalBandPolynomial

/-! # Rescaling the pressure threshold and the velocity weight -/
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

theorem shrink (hα : 0 < α) :
    Tendsto (fun r : ℝ => r^α) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simpa [Real.zero_rpow hα.ne'] using
      (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).continuousWithinAt
        (s := Ioi 0) |>.tendsto
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact Real.rpow_pos_of_pos (mem_Ioi.mp hr) _

theorem Control.rescale (h : Control u κ τ T η a) (hη : 0 < η) (hμ : 0 < μ) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ t ∈ Icc τ T, ∀ r ∈ Ioc (0:ℝ) a, ∀ y,
      ρ^(μ/η)*r^κ < sample (CapMass.cap r) (u t) y → pressure (u t) r κ y ≤ ρ^(-μ) := by
  filter_upwards [self_mem_nhdsWithin,(shrink (div_pos hμ hη)).eventually h] with ρ hr hh
  intro t ht r hr' y hz
  refine (hh t ht r hr' y hz).trans_eq ?_
  rw [← Real.rpow_mul (mem_Ioi.mp hr).le,mul_neg,div_mul_cancel₀ _ hη.ne']

theorem weight (hθ : 3*θ*j < m) (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ((ρ^(-θ))^j)^3 * ρ^m ≤ ε := by
  have h := (((Power.nested (-θ) j).pow 3).mul (Power.base m)).small
    (δ := 0) (by push_cast; linarith)
  simpa only [Real.rpow_zero,mul_one] using h ε hε

theorem width (hr : ρ ∈ Ioc (0:ℝ) 1) (q : ℝ) :
    ρ^(-q)*(ρ^(-1:ℝ)*(ρ^(-1:ℝ)*ρ^(q+3))) ≤ 1 := by
  rw [← Real.rpow_add hr.1,← Real.rpow_add hr.1,← Real.rpow_add hr.1,
    show -q+(-1+(-1+(q+3))) = 1 by ring,Real.rpow_one]
  exact hr.2

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
