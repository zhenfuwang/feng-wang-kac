import FengWangKac.BoltzmannRightPeakClassical

/-! # The critical weak peak test detects every intermediate-range singular time -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RightPeak

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : Powers γ ν₀ A}

theorem local_small (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (he : -2 < γ+2*ν₀) :
    ∃ ε > (0:ℝ), ∀ T > 0, SmallOnRight (-γ-2) u T ε ↔ T ∈ smoothTimes u := by
  obtain ⟨P₂⟩ := regime S.soft hb.exponent.1 hc
  obtain ⟨ε,hε,hh⟩ := improvement P₂ hb f
  obtain ⟨n,hn⟩ := SliceBound.admissible S hb hc
  refine ⟨ε,hε,fun T hT => ⟨fun h => ?_,fun h => ?_⟩⟩
  · obtain ⟨K,hK⟩ := hh hl hT.le h
    rw [SliceBound.regular_iff hl hb hc he hT,SliceBound.height_power hl hb rfl
      (by linarith : 2 ≤ -(γ+ν₀)) hn hT (SliceBound.nonpersistent S φ hb hc he T)]
    exact ⟨_,by linarith only [P₂.gain],K,hK⟩
  have hloc : LocallyBounded u T := by_contra fun h' => h.2 ⟨hT,h'⟩
  exact weak_implies ((Renewal.decay_of_local hl hT.le P₂.pos hloc).weak hl P₂.pos hT.le) hε

theorem weak_at (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (he : -2 < γ+2*ν₀) (ht : 0 < T) :
    WeakPeakAt (-γ-2) u T ↔ T ∈ smoothTimes u := by
  obtain ⟨ε,hε,hh⟩ := local_small hl hb hc he
  refine ⟨fun h => (hh T ht).mp (weak_implies h hε),fun h => ?_⟩
  have ha : 0 < -γ-2 := by linarith only [S.below]
  have hloc : LocallyBounded u T := by_contra fun h' => h.2 ⟨ht,h'⟩
  exact (Renewal.decay_of_local hl ht.le ha hloc).weak hl ha ht.le

theorem decay_at (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (he : -2 < γ+2*ν₀) (ht : 0 < T) :
    RightDecayAt (-γ-2) u T ↔ T ∈ smoothTimes u := by
  have ha : 0 < -γ-2 := by linarith only [S.below]
  refine ⟨fun h => (weak_at hl hb hc he ht).mp (h.weak hl ha ht.le),fun h => ?_⟩
  exact Renewal.decay_of_local hl ht.le ha (by_contra fun h' => h.2 ⟨ht,h'⟩)

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
