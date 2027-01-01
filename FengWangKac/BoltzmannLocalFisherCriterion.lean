import FengWangKac.BoltzmannLocalFisherRegular
import FengWangKac.BoltzmannRibbonPatchGlobal

/-! # Local Fisher and square-root translation characterizations of positive regular times -/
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

def LocalBudget (S : Scheme b γ f) (φ : ℕ → ℕ) (T κ : ℝ) :=
  ∃ s ∈ Ico (0:ℝ) T, ∃ X ≥ (0:ℝ),
    ∀ᵐ t ∂volume.restrict (Ioc s T), Budget S φ t κ X

def LocalIncrement (u : ℝ → Velocity → ℝ) (T κ α : ℝ) :=
  ∃ s ∈ Ico (0:ℝ) T, ∃ X ≥ (0:ℝ),
    ∀ᵐ t ∂volume.restrict (Ioc s T), Increment (u t) κ α X

theorem lower_order (hi : Increment f κ 2 X) (hx : 0 ≤ X)
    (ha : α ∈ Ioc (0:ℝ) 2) : Increment f κ α X := by
  intro R hR x z hz
  refine (hi R hR x z hz).trans ?_
  have h := Real.rpow_le_rpow (norm_nonneg _) hz (sub_nonneg.mpr ha.2)
  by_cases he : ‖z‖ = 0
  · rw [he,Real.zero_rpow ha.1.ne',Real.zero_rpow (by norm_num : (2:ℝ) ≠ 0),mul_zero,mul_zero]
  rw [show (2:ℝ) = 2-α+α by ring,Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm he)),
    show κ-(2-α+α) = κ-2 by ring,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ X*R^(κ-2))).trans_eq ?_) (by positivity)
  rw [mul_assoc,← Real.rpow_add hR,show κ-2+(2-α) = κ-α by ring]

theorem LocalBudget.increment (hl : S.Limit φ u) (h : LocalBudget S φ T κ)
    (ha : α ∈ Ioc (0:ℝ) 2) : LocalIncrement u T κ α := by
  obtain ⟨s,hs,X,hx,hh⟩ := h
  refine ⟨s,hs,X*2^(κ-2),by positivity,?_⟩
  filter_upwards [hh,ae_restrict_mem measurableSet_Ioc] with t ht ht'
  exact lower_order (ht.increment hl (hs.1.trans ht'.1.le)) (by positivity) ha

theorem range (S : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) : -γ-ν₀ ∈ Ico (2:ℝ) 3 :=
  ⟨by linarith,by linarith [S.soft.1,hb.exponent.1]⟩

theorem budget_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) :
    LocalBudget S φ T (-γ-ν₀) ↔ Partial.LocallyBounded u T := by
  have hk := range S hb hc
  constructor
  · rintro ⟨s,hs,X,hx,h⟩
    exact (Budget.thin hl hs.1 hk hx h).regular hl hb hc hs.1 hs.2
  intro h
  obtain ⟨s,hs,X,hx,hh⟩ := regular hl hb hc ht h hk
  refine ⟨s,Ioo_subset_Ico_self hs,X,hx,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
  intro R hR x
  exact (Eventually.of_forall (hh t (Ioc_subset_Icc_self ht') R hR x)).frequently

theorem increment_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) (ha : α ∈ Ioc (-γ-ν₀-2) 2) :
    LocalIncrement u T (-γ-ν₀) α ↔ Partial.LocallyBounded u T := by
  constructor
  · rintro ⟨s,hs,X,hx,h⟩
    exact (thin hl hs.1 (range S hb hc) ha.1 hx h).regular hl hb hc hs.1 hs.2
  intro h
  exact ((budget_iff hl hb hc ht).mpr h).increment hl ⟨by linarith [ha.1],ha.2⟩

end LocalFisher
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
