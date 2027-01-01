import FengWangKac.BoltzmannCriticalBandWait

/-! # Exclusion of simultaneous large pressure and large rescaled cap mass -/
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

theorem exclude (hl : S.Limit φ u) (hs : 0 ≤ s) (hm : ∀ z ∈ Icc s T, Mass (u z) κ K)
    (hw : Window u κ ν₀ τ B s T) (hp : Penalized u n κ ν₀ ε Q d A (Ioc s T))
    (hn : 1 ≤ n) (hτ : 0 < τ) (hB : 1 ≤ B) (hQ : 1 ≤ Q) (hd : 0 < d)
    (hε : 0 < ε) (hr : 0 < r) (ht : t ≤ T) (ha : s ≤ t - τ*r^ν₀)
    (hz : ε*r^κ < maximum n (Q*r) r y (u t)) :
    1 + pressure (u t) r κ y ≤ B * (1 + (A+K/τ)/d) := by
  let a := t - τ*r^ν₀
  have hat : a ≤ t := sub_le_self _ (by positivity)
  have he : t-a = τ*r^ν₀ := sub_sub_cancel _ _
  have hi := hm a ⟨ha,hat.trans ht⟩
  have hk := hi.pos
  have hq := mul_pos (zero_lt_one.trans_le hQ) hr
  have hlip := (evolution_lip hl hq hr hn y).mono
    (show Icc a t ⊆ Ici 0 from fun _ h => (hs.trans ha).trans h.1)
  by_contra! h
  apply hz.not_ge
  refine wait hat hlip (d := K/τ*r^κ/r^ν₀) (by positivity) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_mono (Measure.restrict_mono
      (Ioc_subset_Ioc ha ht) le_rfl) (hp r hr y)] with z hz' hz''
    intro hm'
    have hw' := hw a t ha ht r hr he.le y t (right_mem_Icc.mpr hat) z (Ioc_subset_Icc_self hz')
    have hb' := lt_of_mul_lt_mul_left (h.trans_le hw') (zero_le_one.trans hB)
    have hd' : A+K/τ ≤ d * pressure (u z) r κ y := by
      rw [mul_comm]
      exact (div_le_iff₀ hd).mp (by linarith only [hb'])
    rw [← neg_div,le_div_iff₀ (by positivity)]
    linarith only [hz'' hm',mul_le_mul_of_nonneg_right hd' (Real.rpow_nonneg hr.le κ)]
  · rw [he]
    have he' : K/τ*r^κ/r^ν₀*(τ*r^ν₀) = K*r^κ := by field_simp
    rw [he']
    exact (hi.localized hq hr hn y).trans (le_add_of_nonneg_left (by positivity))

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
