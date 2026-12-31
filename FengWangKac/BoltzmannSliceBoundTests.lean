import FengWangKac.BoltzmannSliceBoundTrace

/-! # Equivalent single-time tests for viscosity bursts on the left boundary -/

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

open LocalMass LocalMass.Kato LocalMass.Kato.InteriorTrace

theorem height_power (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hn : Admissible κ ν₀ n) (ht : 0 < T)
    (hp : ¬ Persistent (S.path ∘ φ) T) :
    FiniteHeight (u T) ↔ ∃ m > κ, ∃ K, CapMass.Growth (u T) 0 K m := by
  constructor
  · rintro ⟨M,hM,hm⟩
    exact ⟨3,by linarith only [he,S.soft.1,hb.exponent.1],_,
      CapMass.of_bounded (hl.density _ ht.le) hm hM le_rfl⟩
  rintro ⟨m,hm,K,h⟩
  exact (finite_height_iff hl hb he hk hn ht hp).mpr fun hB =>
    hp (trace_forces_persistence hl hb he hk hn ht hB
      (h.trace hl ht.le (by linarith : 0 < κ) hm n))

theorem height_trace (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hn : Admissible κ ν₀ n) (ht : 0 < T)
    (hp : ¬ Persistent (S.path ∘ φ) T) :
    FiniteHeight (u T) ↔ Trace (u T) κ n := by
  constructor
  · intro hh
    obtain ⟨m,hm,K,h⟩ := (height_power hl hb he hk hn ht hp).mp hh
    exact h.trace hl ht.le (by linarith : 0 < κ) hm n
  exact fun h => (finite_height_iff hl hb he hk hn ht hp).mpr fun hB =>
    hp (trace_forces_persistence hl hb he hk hn ht hB h)

theorem height_inverse (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hn : Admissible κ ν₀ n) (ht : 0 < T)
    (hp : ¬ Persistent (S.path ∘ φ) T) :
    FiniteHeight (u T) ↔ ∃ B ≥ (0:ℝ), Inverse (u T) κ (n+1) B := by
  have hk' : 0 < κ := by linarith
  constructor
  · intro hh
    obtain ⟨m,hm,K,h⟩ := (height_power hl hb he hk hn ht hp).mp hh
    exact inverse_of_power hl ht.le h hk' hm (Nat.succ_pos _)
  rintro ⟨B,hB,h⟩
  exact (height_trace hl hb he hk hn ht hp).mpr
    (trace_of_test hl hb hk he ht (h.test (hl.density _ ht.le) hk' hB))

theorem unbounded_alternative (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hn : Admissible κ ν₀ n) (ht : 0 < T)
    (h : ¬ FiniteHeight (u T)) :
    Diverges (u T) κ ∨ Escape (u T) κ n ∨ Persistent (S.path ∘ φ) T := by
  rcases InteriorTrace.split (hl.density _ ht.le) (by linarith : 0 < κ) with ha|ha
  · exact Or.inl ha
  right
  by_cases hp : Persistent (S.path ∘ φ) T
  · exact Or.inr hp
  exact Or.inl (escape hl hb hk he ht ha (mt (height_trace hl hb he hk hn ht hp).mpr h))

end SliceBound
end FengWangKac.Boltzmann.Continuation.Viscosity
