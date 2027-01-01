import FengWangKac.BoltzmannCriticalBandAllBalls
import FengWangKac.BoltzmannBalanceTailSlice

/-! # One-sided boundedness of the critical distribution function -/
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

/-- Uniform weak control up to the time under test. Neither endpoint is tested. -/
def Endpoint (u : ℝ → Velocity → ℝ) (T P : ℝ) : Prop :=
  ∃ s ∈ Ico (0:ℝ) T, ∃ X ≥ (1:ℝ), ∀ t ∈ Ioo s T, HighTail.Weak (u t) P 1 X

theorem Endpoint.closed (h : Endpoint u T P) (hl : S.Limit φ u) (hp : 2 ≤ P) :
    ∃ s ∈ Ico (0:ℝ) T, ∃ X, ∀ t ∈ Icc s T, BalanceTail.Decay (u t) P X := by
  obtain ⟨s,hs,X,hX,hh⟩ := h
  refine ⟨s,hs,2*X,fun t ht M hM => ?_⟩
  have h₁ := Superlevel.continuity (T := T) hl hs.1 hM
    (continuousOn_const (c := M)) (fun _ _ => le_rfl)
  have h₂ : IsClosed {z ∈ Icc s T | Superlevel.tail M (u z) ≤ 2*X*M^(1-P)} :=
    isClosed_Icc.isClosed_le h₁ continuousOn_const
  have h₃ := closure_minimal (show Ioo s T ⊆ {z ∈ Icc s T |
      Superlevel.tail M (u z) ≤ 2*X*M^(1-P)} from fun z hz =>
    ⟨Ioo_subset_Icc_self hz,
     BalanceTail.of_weak (hl.density z (hs.1.trans hz.1.le)) hp hX (hh _ hz) M hM⟩) h₂
  rw [closure_Ioo hs.2.ne] at h₃
  exact (h₃ ht).2

theorem endpoint_of_regular (hl : S.Limit φ u) (ht : 0 < T)
    (h : Partial.LocallyBounded u T) (hp : 1 ≤ P) : Endpoint u T P := by
  obtain ⟨δ,hδ,M,hM,h⟩ := h
  refine ⟨max 0 (T-δ),⟨le_max_left _ _,max_lt ht (by linarith)⟩,(max 1 M)^(P-1),
    Real.one_le_rpow (le_max_left _ _) (sub_nonneg.mpr hp),fun t ht' => ?_⟩
  have ht₀ := (le_max_left _ _).trans ht'.1.le
  refine BalanceTail.of_regular (hl.density _ ht₀) (h _ ?_) hp
  rw [mem_ball,Real.dist_eq,abs_lt]
  constructor <;> linarith [(le_max_right _ _).trans_lt ht'.1,ht'.2]

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
