import FengWangKac.BoltzmannAdaptiveWeighted

/-! # Exact extinction of the matched excess at regular times -/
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

def Condition (u : ℝ → Velocity → ℝ) (κ ν₀ T : ℝ) : Prop :=
  ∃ X r₀, Averages u κ ν₀ T X r₀

theorem quiet (hl : S.Limit φ u) (hT : 0 < T) (hν : 0 < ν₀) (hu : κ < 3)
    (h : LocallyBounded u T) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (T-r^ν₀) T, Superlevel.tail (r^(κ-3)) (u t) = 0 := by
  obtain ⟨δ,hδ,M,hM,hb⟩ := h
  have h₀ : 0 < min δ T := lt_min hδ hT
  filter_upwards [self_mem_nhdsWithin,(shrink hν).eventually
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT h₀)),(shrink (sub_pos.mpr hu)).eventually
    (eventually_mem_set.mpr (Ioc_mem_nhdsGT (inv_pos.mpr hM)))] with r hr h₁ h₂ t ht
  have hr' := mem_Ioi.mp hr
  have ht' : T-r^ν₀ ≤ t := ht.1
  have h₃ := h₁.2.trans_le (min_le_right _ _)
  have h₄ := h₁.2.trans_le (min_le_left _ _)
  have h₅ : M ≤ r^(κ-3) := by
    rw [← neg_sub 3 κ,Real.rpow_neg hr'.le]
    exact (inv_inv M).symm.trans_le (one_div_le_one_div_of_le h₂.1 h₂.2 |>
      (fun hh => by simpa only [one_div] using hh))
  apply (Superlevel.tail_zero (hl.density t (by linarith)) (hM.trans_le h₅)).mpr
  have ht₀ : t ∈ Metric.ball T δ := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [ht.2]
  filter_upwards [hb t ht₀] with v hv
  exact hv.trans h₅

theorem of_regular (hl : S.Limit φ u) (hT : 0 < T) (hν : 0 < ν₀) (hu : κ < 3)
    (h : LocallyBounded u T) : Condition u κ ν₀ T := by
  obtain ⟨a,ha,hh⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (quiet hl hT hν hu h)
  have h₀ (r : ℝ) (hr : r ∈ Ioc 0 a) (s t : ℝ) (hs : T-r^ν₀ ≤ s) (ht : t ≤ T) :
      (∫ z in Ioc s t, Superlevel.tail (r^(κ-3)) (u z)) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro z hz
    exact hh hr z ⟨hs.trans hz.1.le,hz.2.trans ht⟩
  refine ⟨1,a,ha,one_pos,?_,?_⟩
  · intro r hr s t hs _ ht
    rw [h₀ r hr s t hs ht]
    have := hr.1
    positivity
  intro δ hδ
  refine ⟨δ,⟨hδ,le_rfl⟩,?_⟩
  intro r hr t hs ht
  rw [h₀ r hr _ t hs ht]
  have := hr.1
  positivity

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
