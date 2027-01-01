import FengWangKac.BoltzmannLocalFisherMass

/-! # Local square-root increments above the strict gap rule out plate concentration -/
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

theorem select (hk : κ < 3) (hd : 0 < δ) (ha : κ-2 < α) (hη : 0 < η)
    (K X : ℝ) :
    ∃ H > (0:ℝ), ∃ J ≥ (1:ℝ), H ≤ 2*J ∧ amount H K κ ≤ δ ∧
      2*X*(2*J)^(κ-α)*H^α ≤ η*J^2 := by
  obtain ⟨H,hH,h⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (large_cost (sub_pos.mpr hk) hd (2*K/(π*4/3)))).exists
  have hH' := one_pos.trans_le hH
  obtain ⟨J,hJ,hj⟩ := ((eventually_ge_atTop H).and
    (large_cost (show 0 < 2-(κ-α) by linarith) hη (2*X*2^(κ-α)*H^α))).exists
  have hp := hH'.trans_le hJ
  refine ⟨H,hH',J,hH.trans hJ,by linarith,?_,?_⟩
  · unfold amount
    rwa [neg_sub,div_mul_eq_mul_div,mul_assoc] at h
  rw [Real.mul_rpow (by norm_num) hp.le]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hj (sq_nonneg J))
  rw [mul_assoc _ (J^(-(2-(κ-α)))) (J^2),← Real.rpow_two J,← Real.rpow_add hp,
    show -(2-(κ-α))+2 = κ-α by ring]
  ring

theorem thin (hl : S.Limit φ u) (hs : 0 ≤ s) (hk : κ ∈ Ico (2:ℝ) 3)
    (ha : κ-2 < α) (hx : 0 ≤ X)
    (h : ∀ᵐ t ∂volume.restrict (Ioc s T), Increment (u t) κ α X) :
    Thin u s T κ := by
  have ha' : 0 ≤ α := by linarith [hk.1]
  obtain ⟨K,hK,hm⟩ := mass_bound (show κ ∈ Ioo (0:ℝ) 3 from
    ⟨by linarith [hk.1],hk.2⟩) ha' hx
  intro δ hd η hη
  obtain ⟨H,hH,J,hJ,he,hδ,h₁⟩ := select hk.2 hd ha hη K X
  refine ⟨J,hJ,fun r hr => ?_⟩
  filter_upwards [h,ae_restrict_mem measurableSet_Ioc] with t ht ht'
  intro x e
  have hf := hl.density _ (hs.trans ht'.1.le)
  have h₂ := ht.scaled hf hx ha' hr hH he ((hm hf ht).ball _ (mul_pos hH hr)) hδ x
  refine (setIntegral_mono_set
    (excess_int hf (by positivity : 0 ≤ δ*r^(κ-3))).integrableOn (ae_of_all _ (excess_nn _ _))
    (show plate x e J r ⊆ closedBall x (2*J*r) from inter_subset_left).eventuallyLE).trans ?_
  exact h₂.trans (mul_le_mul_of_nonneg_right h₁ (Real.rpow_nonneg hr.le _))

end LocalFisher
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
