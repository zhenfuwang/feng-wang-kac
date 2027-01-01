import FengWangKac.BoltzmannMassLeftPrefix

/-! # A test on a subsequence of finite lists of dyadic scales -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace MassTime
open RightPeak CapMass LocalMass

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
variable {P₂ : RightPeak.Powers γ ν₀ A}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}
namespace Left
open LocalMass.Kato LocalMass.Kato.InteriorTrace
open LocalMass.Kato.InteriorTrace.CriticalBand
variable {c₁ c₂ d₃ t₁ r₁ N₁ B₁ P₄ Y₂ : ℝ}

/-- A finite upper bound on the mean costs is needed only along an
unbounded sequence of prefix lengths. -/
def Few (u : ℝ → Velocity → ℝ) (A b₁ s T : ℝ) : Prop :=
  ∃ B > (0:ℝ), ∃ P : ℕ → ℝ, (∀ i, 0 ≤ P i) ∧
    (∀ i, Budget u A b₁ s T (radius (i+1)) (P i)) ∧
    ∃ᶠ n in atTop, ∑ i ∈ Finset.range n, P i ≤ B*n

theorem of_average (h : Average u A b₁ s T) : Few u A b₁ s T := by
  obtain ⟨B,hB,P,hp,h₁,h₂⟩ := h
  exact ⟨B,hB,P,hp,h₁,(Eventually.of_forall h₂).frequently⟩

theorem Few.stages (h : Few u A b₁ s T) (he : 0 < E) :
    ∃ M > (0:ℝ), ∃ P : ℕ → ℝ, (∀ i, 0 ≤ P i) ∧
      (∀ i, 3 ≤ P i ∨ Budget u A b₁ s T (radius (i+1)) M) ∧
      ∃ᶠ n in atTop, ∑ i ∈ Finset.range n, P i ≤ E*n := by
  obtain ⟨K,hK,P,hp,hb,h⟩ := h
  refine ⟨3*K/E,by positivity,fun i => E/K * P i,
    fun i => mul_nonneg (by positivity) (hp i),fun n => ?_,?_⟩
  · rcases le_total (P n) (3*K/E) with h'|h'
    · exact Or.inr ((hb n).mono (radius_pos _) h')
    left
    dsimp only
    rw [div_mul_eq_mul_div,le_div_iff₀ hK]
    exact (div_le_iff₀' he).mp h'
  apply h.mono
  intro n hn
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ E/K)).trans_eq ?_
  field_simp

theorem Few.restrict (h : Few u A b₁ s T) (hs : s ≤ s₀) (ht : T₀ ≤ T) :
    Few u A b₁ s₀ T₀ := by
  obtain ⟨B,hB,P,hp,h₁,h₂⟩ := h
  exact ⟨B,hB,P,hp,fun i R hR τ d X hτ hd hu =>
    h₁ i R hR τ d X (hs.trans hτ) hd (hu.trans ht),h₂⟩

end Left
end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
