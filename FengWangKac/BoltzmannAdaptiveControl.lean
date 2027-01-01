import FengWangKac.BoltzmannAdaptiveSmall

/-! # An all-radius power bound on pressure above the critical cap height -/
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
namespace Adaptive
open Partial
variable {n₂ n₃ n₄ : ℕ} {β₀ γ₂ j₀ l₀ X₁ M₀ M₁ Y₁ Y₂ D₃ θ₁ θ₂ V₀ V₁ P₃ N₃ ε₁ ε₂ : ℝ}

def Control (u : ℝ → Velocity → ℝ) (κ ν₀ T η : ℝ) : Prop :=
  ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (0:ℝ) T, ∀ r > (0:ℝ), T-t ≤ r^ν₀/8 →
    ∀ y, ρ*r^κ < sample (CapMass.cap r) (u t) y → pressure (u t) r κ y ≤ ρ^(-η)

theorem Averages.control (h : Averages u κ ν₀ T X r₀) (hl : S.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hk : 2 ≤ κ) (he : κ = -(γ+ν₀))
    (hT : 0 < T) : ∃ η > (0:ℝ), Control u κ ν₀ T η := by
  obtain ⟨α,hα,a,ha,η,hη,hh⟩ := small h hl hb hk he hT
  have hk' : 0 < κ := by linarith
  let m := 1+2*α*κ+2*η
  have h₁ := (Power.nested 2 (-η)).small (δ := -m) (by unfold m; linarith [mul_pos hα hk'])
  have h₂ := ((Power.nested (2*α) (-κ)).mul (Power.const (a^(-κ)))).small
    (δ := -m) (by unfold m; linarith)
  refine ⟨m,by unfold m; positivity,?_⟩
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2),
    (shrink (by norm_num : (0:ℝ) < 2)).eventually hh,h₁.unit,h₂.unit]
    with ρ hρ hh' hu hv t ht r hr hd y hy
  have hρ' := hρ.1
  rcases le_total r ((ρ^(2:ℝ))^α*a) with hw|hw
  · refine (hh' t ht.2 r ⟨hr,hw⟩ hd y (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right ?_ (by positivity)) hy)).trans hu
    norm_num
    nlinarith only [mul_le_mul_of_nonneg_left hρ.2 hρ'.le]
  refine (unit_pressure (hl.density t ht.1) hk' hr y).trans
    ((Real.rpow_le_rpow_of_nonpos (by positivity) hw (by linarith)).trans ?_)
  rw [Real.mul_rpow (by positivity : 0 ≤ (ρ^(2:ℝ))^α) ha.le,← Real.rpow_mul hρ'.le]
  exact hv

theorem Control.rescale (h : Control u κ ν₀ T η) (hη : 0 < η) (hμ : 0 < μ) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (0:ℝ) T, ∀ r > (0:ℝ), T-t ≤ r^ν₀/8 →
      ∀ y, ρ^(μ/η)*r^κ < sample (CapMass.cap r) (u t) y → pressure (u t) r κ y ≤ ρ^(-μ) := by
  filter_upwards [self_mem_nhdsWithin,(shrink (div_pos hμ hη)).eventually h] with ρ hr hh
  intro t ht r hr' hw y hz
  refine (hh t ht r hr' hw y hz).trans_eq ?_
  rw [← Real.rpow_mul (mem_Ioi.mp hr).le,mul_neg,div_mul_cancel₀ _ hη.ne']

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
