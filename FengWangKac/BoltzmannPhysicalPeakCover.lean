import FengWangKac.BoltzmannPhysicalPeakZero

/-! # Gluing signed integral comparisons on a two-set open cover -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace SharpPeak.Physical
open Fisher.LocalCap Nested.Endpoint.Polynomial
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
open Peaks Smoothing
open Appendix.Regularized hiding height
variable {F B₀ : ℝ → ℝ}
open Appendix.ClassicalUpgrade Appendix.ClassicalUpgrade.HigherOrder
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
variable {Z₀ Z₁ : ℝ → ℝ} {E₀ : Set ℝ} {a₀ a₁ a₂ d₁ V₀ A₀ : ℝ}
variable {ξ : Velocity} {m₁ : ℕ}

variable {E₁ : Set ℝ}

def Estimate (F B₀ Z₀ : ℝ → ℝ) (p G s t : ℝ) :=
  F s + p*(∫ r in s..t, Z₀ r) ≤ F t + G*(∫ r in s..t, B₀ r)

theorem glue (hs : s ≤ t) (ho : IsOpen E₀) (ho' : IsOpen E₁)
    (he : Icc s t ⊆ E₀ ∪ E₁)
    (hB : ∀ a b, s ≤ a → a ≤ b → b ≤ t → IntervalIntegrable B₀ volume a b)
    (hZ : ∀ a b, s ≤ a → a ≤ b → b ≤ t → IntervalIntegrable Z₀ volume a b)
    (h : ∀ a b, s ≤ a → a ≤ b → b ≤ t → (Icc a b ⊆ E₀ ∨ Icc a b ⊆ E₁) →
      Estimate F B₀ Z₀ p G a b) :
    Estimate F B₀ Z₀ p G s t := by
  let c : Bool → Set (Icc s t) := fun i => Subtype.val ⁻¹' (if i then E₀ else E₁)
  have h₁ : ∀ i, IsOpen (c i) := by
    intro i
    cases i
    · exact ho'.preimage continuous_subtype_val
    exact ho.preimage continuous_subtype_val
  have h₂ : univ ⊆ ⋃ i, c i := by
    intro r _
    rcases he r.property with hr|hr
    · exact mem_iUnion.mpr ⟨true,hr⟩
    exact mem_iUnion.mpr ⟨false,hr⟩
  obtain ⟨w,hw,hw',⟨m,hm⟩,hv⟩ := exists_monotone_Icc_subset_open_cover_Icc hs h₁ h₂
  have ha (n : ℕ) : Estimate F B₀ Z₀ p G s (w n) := by
    induction n with
    | zero => rw [hw]; simp [Estimate]
    | succ n ih =>
      have hx : (w n:ℝ) ≤ (w (n+1):ℝ) := hw' (Nat.le_succ n)
      have hy := (w n).property
      have hz := (w (n+1)).property
      obtain ⟨i,hi⟩ := hv n
      have hk : Icc (w n:ℝ) (w (n+1):ℝ) ⊆ (if i then E₀ else E₁) :=
        fun r hr => hi (a := ⟨r,hy.1.trans hr.1,hr.2.trans hz.2⟩) ⟨hr.1,hr.2⟩
      have hh := h _ _ hy.1 hx hz.2 (by cases i; exact Or.inr hk; exact Or.inl hk)
      unfold Estimate at ih hh ⊢
      rw [← intervalIntegral.integral_add_adjacent_intervals (hZ _ _ le_rfl hy.1 hy.2)
        (hZ _ _ hy.1 hx hz.2),← intervalIntegral.integral_add_adjacent_intervals
        (hB _ _ le_rfl hy.1 hy.2) (hB _ _ hy.1 hx hz.2)]
      linarith only [ih,hh]
  have hx := ha m
  rw [hm m le_rfl] at hx
  exact hx

end SharpPeak.Physical
end FengWangKac.Boltzmann.Continuation.Partial
