import FengWangKac.BoltzmannHSLmBounds

/-! # Diagonal extraction for countably many observations -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



theorem diagonal {ι E : Type*} [Nonempty ι] [Countable ι] [TopologicalSpace E]
    (G : ι → ℕ → E)
    (h : ∀ i (φ : ℕ → ℕ), ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ x, Tendsto (fun n => G i (φ (ψ n))) atTop (𝓝 x)) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ i, ∃ x, Tendsto (fun n => G i (χ n)) atTop (𝓝 x) := by
  obtain ⟨obs,hobs⟩ := exists_surjective_nat ι
  choose ψ hψ hh using h
  let row : ℕ → ℕ → ℕ := Nat.rec id (fun k φ => φ ∘ ψ (obs k) φ)
  have he (k n : ℕ) : row (k+1) n = row k (ψ (obs k) (row k) n) := rfl
  have hr (k) : StrictMono (row k) := by
    induction k with
    | zero => exact strictMono_id
    | succ k ih => exact ih.comp (hψ (obs k) (row k))
  have ha (i j : ℕ) (hij : i ≤ j) (n : ℕ) : ∃ m ≥ n, row j n = row i m := by
    induction hij generalizing n with
    | refl => exact ⟨n,le_rfl,rfl⟩
    | @step j hj ih =>
      rw [he]
      obtain ⟨m,hm,heq⟩ := ih (ψ (obs j) (row j) n)
      exact ⟨m,((hψ _ _).id_le _).trans hm,heq⟩
  let χ (n : ℕ) := row n n
  refine ⟨χ,strictMono_nat_of_lt_succ (fun n => ?_),?_⟩
  · obtain ⟨m,hm,heq⟩ := ha n (n+1) (Nat.le_succ _) (n+1)
    unfold χ
    rw [heq]
    exact hr n (Nat.lt_of_succ_le hm)
  intro i
  obtain ⟨k,rfl⟩ := hobs i
  obtain ⟨x,hx⟩ := hh (obs k) (row k)
  refine ⟨x,?_⟩
  intro U hU
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hx hU)
  refine eventually_atTop.2 ⟨max (k+1) N,fun n hn => ?_⟩
  obtain ⟨hk,hN'⟩ := max_le_iff.mp hn
  obtain ⟨m,hm,heq⟩ := ha _ _ hk n
  change G (obs k) (row n n) ∈ U
  rw [heq,he]
  exact hN m (hN'.trans hm)

end Continuation.Viscosity
end FengWangKac.Boltzmann
