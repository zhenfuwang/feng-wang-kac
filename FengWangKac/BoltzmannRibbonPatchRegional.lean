import FengWangKac.BoltzmannRibbonPatchLoss

/-! # Scale-invariant local weak control with a spatial power below two -/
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
namespace RibbonPatch
open LocalMass.Interior CriticalBand Packets Sharp.Rosenthal
variable {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}

open Superlevel

/-- Scaling-critical local excess on every ball. -/
def Regional (f : Velocity → ℝ) (P α X : ℝ) :=
  ∀ R > (0:ℝ), ∀ x, ∀ M > (0:ℝ),
    (∫ v in closedBall x R, Superlevel.excess M f v) ≤ X*R^α*M^(1-P)

theorem Regional.level (h : Regional f P α X) (hf : Density f) (he : α+(κ-3)*(1-P) = κ)
    (hr : 0 < r) (hj : 1 ≤ J) (hd : 0 < δ)
    (ha : X*2^α*δ^(1-P)*J^(-(2-α)) ≤ η) : Level f κ δ η J r := by
  have hj' := one_pos.trans_le hj
  intro x e
  refine (setIntegral_mono_set
    (excess_int hf (by positivity : 0 ≤ δ*r^(κ-3))).integrableOn (ae_of_all _ (excess_nn _ _))
    (show plate x e J r ⊆ closedBall x (2*J*r) from inter_subset_left).eventuallyLE).trans ?_
  refine (h (2*J*r) (by positivity) x _ (show 0 < δ*r^(κ-3) by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ha (sq_nonneg J)) (Real.rpow_nonneg hr.le κ))
  rw [Real.mul_rpow (by positivity) hr.le,Real.mul_rpow (by norm_num) hj'.le,
    Real.mul_rpow hd.le (by positivity),← Real.rpow_mul hr.le]
  have h₁ := (Real.rpow_add hr α ((κ-3)*(1-P))).symm
  rw [he] at h₁
  have h₂ : J^(-(2-α))*J^2 = J^α := by
    rw [← Real.rpow_two,← Real.rpow_add hj',show -(2-α)+2 = α by ring]
  rw [mul_assoc _ (J^(-(2-α))) (J^2),h₂,← h₁]
  ring

theorem thin_of_regional (hl : S.Limit φ u) (hs : 0 ≤ s) (he : α+(κ-3)*(1-P) = κ) (ha : α < 2)
    (h : ∀ᵐ t ∂volume.restrict (Ioc s T), Regional (u t) P α X) :
    Thin u s T κ := by
  intro δ hd η hη
  obtain ⟨J,hJ,hJ'⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (large_cost (sub_pos.mpr ha) hη (X*2^α*δ^(1-P)))).exists
  refine ⟨J,hJ,fun _ hr => ?_⟩
  filter_upwards [h,ae_restrict_mem measurableSet_Ioc] with t ht ht'
  exact ht.level (hl.density _ (hs.trans ht'.1.le)) he hr hJ hd hJ'

theorem regional_zero (hf : Density f) (hw : BalanceTail.Decay f P X) : Regional f P 0 X := by
  intro R _ x M hm
  rw [Real.rpow_zero,mul_one]
  exact (setIntegral_le_integral (excess_int hf hm.le) (ae_of_all _ (excess_nn _ _))).trans
    (hw _ hm)

end RibbonPatch
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
