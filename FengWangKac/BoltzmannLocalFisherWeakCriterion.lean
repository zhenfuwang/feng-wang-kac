import FengWangKac.BoltzmannLocalFisherSpikes

/-! # Regularity is equivalent to vanishing weak time occupancy of local Fisher energy -/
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

theorem weak_necessary (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) (hH : 0 < H)
    (hk : κ ∈ Ico (2:ℝ) 3) (h : Partial.LocallyBounded u T) :
    WeakEnergy S φ T H ν₀ κ := by
  let j := (κ+3)/2
  have hj : κ < j := by unfold j; linarith [hk.2]
  have hj' : j ∈ Ico (2:ℝ) 3 := ⟨hk.1.trans hj.le,by unfold j; linarith [hk.2]⟩
  obtain ⟨s,hs,X,hX,hh⟩ := regular hl hb hc ht h hj'
  intro δ hδ
  filter_upwards [small_cost (sub_pos.mpr hj) hδ (X*2^(j-2)*H),
    small_cost hb.exponent.1 (sub_pos.mpr hs.2) H,self_mem_nhdsWithin] with r he hr hr'
  intro A hA
  have hp := mem_Ioi.mp hr'
  rcases (spikes S φ T H ν₀ r A).eq_empty_or_nonempty with hem|⟨t,ht',x,hx⟩
  · rw [hem,measureReal_empty,mul_zero]
    positivity
  obtain ⟨n,hn⟩ := hx.exists
  have ha := hn.le.trans (hh t ⟨by linarith only [hr,ht'.1],ht'.2.le⟩ (2*r) (by positivity) x n)
  have hm := measureReal_mono (μ := volume) (show spikes S φ T H ν₀ r A ⊆ Ioo (T-H*r^ν₀) T
    from fun _ h' => h'.1) measure_Ioo_lt_top.ne
  rw [Real.volume_real_Ioo_of_le (sub_le_self _ (by positivity)),sub_sub_cancel] at hm
  refine (mul_le_mul ha hm measureReal_nonneg (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hp.le (κ-2+ν₀)))
  rw [Real.mul_rpow (by norm_num) hp.le,mul_assoc _ (r^(j-κ)),← Real.rpow_add hp,
    show j-κ+(κ-2+ν₀) = j-2+ν₀ by ring,Real.rpow_add hp]
  ring

theorem gaps_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) (hH : 0 < H) :
    WeakGaps u T H ν₀ (-γ-ν₀) ↔ Partial.LocallyBounded u T := by
  have hn := hb.exponent.1
  constructor
  · intro h
    exact (FreeCone.weak_iff hl hb hc ht hH).mp
      (h.weak hl hH ht hn ⟨by linarith,by linarith [S.soft.1]⟩)
  exact fun h => (weak_necessary hl hb hc ht hH (range S hb hc) h).gaps_bound hl ht hn

theorem weak_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) (hH : 0 < H) :
    WeakEnergy S φ T H ν₀ (-γ-ν₀) ↔ Partial.LocallyBounded u T :=
  ⟨fun h => (gaps_iff hl hb hc ht hH).mp (h.gaps_bound hl ht hb.exponent.1),
    weak_necessary hl hb hc ht hH (range S hb hc)⟩

end LocalFisher
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
