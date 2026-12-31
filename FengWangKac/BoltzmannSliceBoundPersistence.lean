import FengWangKac.BoltzmannSliceBoundPropagation

/-! # A bounded critical trace forces any burst to persist to the left -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace SliceBound

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Relaxation Fisher.LocalCap
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}

def Persistent (paths : ℕ → ℝ → Velocity → ℝ) (T : ℝ) :=
  ∃ s ∈ Ico (0:ℝ) T, ∀ τ ∈ Ico s T, ∀ U : ℝ,
    ∀ᶠ n in atTop, ∀ t ∈ Icc s τ, ∃ v, U < paths n t v

theorem persistent (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : γ+κ = -ν₀) (hk : 0 < κ) (hj : j ∈ Ioo κ 3)
    (hg : CapMass.LeftGrowth u T j) (hB : Burst (S.path ∘ φ) T) :
    Persistent (S.path ∘ φ) T := by
  obtain ⟨s,hs,K,hK,hi⟩ := hg
  have hT := hs.1.trans_lt hs.2
  let α := -(γ+2)
  have ha : 0 < α := by unfold α; linarith only [S.below]
  obtain ⟨P,hP,hp⟩ := Smoothing.high_before S φ hT.le ha (by unfold α; ring)
  refine ⟨s,hs,fun τ hτ U => ?_⟩
  obtain ⟨B,hb',h⟩ := propagate hl hb he hk hj hK hs.1 hi U
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min (sub_pos.mpr hτ.2)
    (div_pos (Real.rpow_pos_of_pos hb' (-α)) hP))
  have ht : τ ≤ T-δ := by linarith only [hδ'.trans_le (min_le_left _ _)]
  have hc : T-δ ∈ Ico 0 T := ⟨hs.1.trans (hτ.1.trans ht),sub_lt_self _ hδ⟩
  have hh : P*(T-(T-δ)) < B^(-α) := by
    rw [sub_sub_cancel]
    exact (lt_div_iff₀' hP).mp (hδ'.trans_le (min_le_right _ _))
  filter_upwards [h,hp T ⟨hT,le_rfl⟩ hB _ hc B hb' hh] with n hn hn' t ht'
  by_contra! hm
  obtain ⟨v,hv⟩ := hn'
  exact hv.not_ge (hn t ⟨ht'.1,ht'.2.trans hτ.2.le⟩ hm _
    ⟨ht'.2.trans ht,hc.2.le⟩ v)

theorem Persistent.interval (h : Persistent (S.path ∘ φ) T) :
    ∃ s ∈ Ico (0:ℝ) T, Ioo s T ⊆ {t | 0 < t ∧ Burst (S.path ∘ φ) t} := by
  obtain ⟨s,hs,hh⟩ := h
  refine ⟨s,hs,fun t ht => ⟨hs.1.trans_lt ht.1,fun δ hδ M => ?_⟩⟩
  filter_upwards [hh t ⟨ht.1.le,ht.2⟩ M] with n hn
  exact ⟨t,Metric.mem_ball_self hδ,hn t (right_mem_Icc.mpr ht.1.le)⟩

end SliceBound
end FengWangKac.Boltzmann.Continuation.Viscosity
