import FengWangKac.BoltzmannLocalFisherScale

/-! # Recover critical mass growth from a local increment estimate -/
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

theorem mass_step (hi : Increment f κ α X) (hf : Density f)
    (hx : 0 ≤ X) (ha : 0 ≤ α) (hr : 0 < r) (hH : 2 ≤ H)
    (hh : H^(-(3-κ)) ≤ 1/4) (hK : 1 ≤ K) (hX : 4*X*H^κ ≤ K)
    (hm : ∀ v, (∫ w in closedBall v (H*r), f w) ≤ K*(H*r)^κ) (x : Velocity) :
    (∫ v in closedBall x r, f v) ≤ K*r^κ := by
  have hH' : 0 < H := by linarith
  let δ := amount H K κ
  have hd : 0 < δ := amount_pos hH' (by linarith) κ
  have he := hi.scaled hf hx ha hr hH' le_rfl hm (le_refl δ) x
  have h₁ : π*4/3*δ ≤ K/2 := by
    rw [show π*4/3*δ = 2*(K*H^(-(3-κ))) by
      unfold δ amount
      rw [mul_div_cancel₀ _ (by positivity),neg_sub]]
    linarith only [mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ K)]
  rw [mul_assoc (2*X),← Real.rpow_add hH',sub_add_cancel] at he
  refine (ball_excess hf (by positivity : 0 < δ*r^(κ-3)) hr x).trans ?_
  rw [scaled_volume hr]
  have hsub : closedBall x r ⊆ closedBall x (H*r) :=
    closedBall_subset_closedBall (le_mul_of_one_le_left hr.le (by linarith))
  have h₂ := (setIntegral_mono_set (excess_int hf (by positivity : 0 ≤ δ*r^(κ-3))).integrableOn
    (ae_of_all _ (excess_nn _ _)) hsub.eventuallyLE).trans he
  linarith only [h₂,mul_le_mul_of_nonneg_right h₁ (Real.rpow_nonneg hr.le κ),
    mul_le_mul_of_nonneg_right hX (Real.rpow_nonneg hr.le κ)]

theorem mass_bound (hk : κ ∈ Ioo (0:ℝ) 3) (ha : 0 ≤ α) (hx : 0 ≤ X) :
    ∃ K ≥ (1:ℝ), ∀ ⦃f : Velocity → ℝ⦄, Density f → Increment f κ α X → Mass f κ K := by
  obtain ⟨H,hH,h⟩ := ((eventually_ge_atTop (2:ℝ)).and
    (large_cost (sub_pos.mpr hk.2) (by norm_num : (0:ℝ) < 1/4) 1)).exists
  rw [one_mul] at h
  let K := max 1 (4*X*H^κ)
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨K,hK,?_⟩
  intro f hf hi
  have hlarge (r) (hr : 1 ≤ r) (x : Velocity) :
      (∫ v in closedBall x r, f v) ≤ K*r^κ :=
    (setIntegral_le_integral hf.integrable (ae_of_all _ hf.nonneg)).trans
      (hf.mass.trans_le (one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow hr hk.1.le)))
  have hsmall : ∀ r ∈ Ioc (0:ℝ) 1, ∀ x : Velocity,
      (∫ v in closedBall x r, f v) ≤ K*r^κ := by
    refine LogMorrey.descend 1 ?_
    intro r hr ih
    refine mass_step hi hf hx ha hr.1 hH h hK (le_max_right _ _) ?_
    rcases le_total 1 (H*r) with ht|ht
    · exact hlarge _ ht
    exact ih _ ⟨mul_le_mul_of_nonneg_right hH hr.1.le,ht⟩
  refine ⟨hf,hK,fun r hr => ?_⟩
  rcases le_total r 1 with h'|h'
  · exact hsmall r ⟨hr,h'⟩
  exact hlarge r h'

end LocalFisher
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
