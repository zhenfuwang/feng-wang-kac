import FengWangKac.BoltzmannMassTimeDyadic

/-! # Allowing a positive density of exceptional octaves -/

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

/-- An octave may be omitted at the expense of three units, the binary
logarithm of the elementary growth factor eight. -/
def Sparse (u : ℝ → Velocity → ℝ) (A b₁ s T E : ℝ) : Prop :=
  ∃ M B : ℝ, 0 < M ∧ ∃ P : ℕ → ℝ, (∀ n, 0 ≤ P n) ∧
    (∀ n, 3 ≤ P n ∨ Budget u A b₁ s T (radius (n+1)) M) ∧
    ∀ n, ∑ i ∈ Finset.range n, P i ≤ B+E*n

/-- The arithmetic means of the concentration costs are uniformly bounded. -/
def Average (u : ℝ → Velocity → ℝ) (A b₁ s T : ℝ) : Prop :=
  ∃ K > (0:ℝ), ∃ P : ℕ → ℝ, (∀ n, 0 ≤ P n) ∧
    (∀ n, Budget u A b₁ s T (radius (n+1)) (P n)) ∧
    ∀ n, ∑ i ∈ Finset.range n, P i ≤ K*n

theorem Budget.mono (hb : Budget u A b₁ s T r P) (hr : 0 < r)
    (hp : P ≤ M) : Budget u A b₁ s T r M := by
  intro R hR τ h X hτ hh ht hx hi
  have hp' := hr.trans_le hR.1
  exact (hb _ hR _ _ _ hτ hh ht hx hi).trans (mul_le_mul_of_nonneg_right hp (by positivity))

theorem Average.sparse (ha : Average u A b₁ s T) (he : 0 < E) :
    Sparse u A b₁ s T E := by
  obtain ⟨K,hK,P,hp,hb,h⟩ := ha
  refine ⟨3*K/E,0,by positivity,fun i => E/K * P i,
    fun i => mul_nonneg (by positivity) (hp i),fun n => ?_,fun n => ?_⟩
  · rcases le_total (P n) (3*K/E) with h'|h'
    · exact Or.inr ((hb n).mono (radius_pos _) h')
    left
    dsimp only
    rw [div_mul_eq_mul_div,le_div_iff₀ hK]
    exact (div_le_iff₀' he).mp h'
  rw [← Finset.mul_sum,zero_add]
  refine (mul_le_mul_of_nonneg_left (h n) (by positivity : 0 ≤ E/K)).trans_eq ?_
  field_simp

end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
