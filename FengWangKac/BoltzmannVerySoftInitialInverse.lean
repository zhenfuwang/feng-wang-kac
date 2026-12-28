import FengWangKac.BoltzmannAppendixFixedLimit
import FengWangKac.BoltzmannVerySoftTheorem

/-! # The short-time inverse particle rate from a strict gap at time zero -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}

open Appendix

/-- The original Gaussian envelope can still be used in the master equation,
even if the refined comparison uses different constants for the reference. -/
theorem LogSolution.inverse_with_datum (hu : LogSolution b γ u T c C a A L)
    (hf : GaussianDatum (u 0) B α) (hb : PowerAngles b β ν₀ θ l D)
    (hγ : VerySoft γ) (ha : A < 2*a) :
    ∃ R > 0, ∀ (n : ℕ) (hn : 2 ≤ n),
      let X := hf.solution hn hb.folded hγ.nonpos
      WeakMaster b γ (u 0) B α (fun t => X t) ∧ FiniteRate X u T (R/n) := by
  have hi := hu.initial
  obtain ⟨R,hR,hr⟩ := very_soft_inverse hi.bounds.lower_pos hi.bounds.upper_pos
    hi.bounds.decay hi.logControl.nonneg hγ hb ha T
  refine ⟨R,hR,fun n hn => ⟨hf.weak_master hn hb.folded hγ.1.le hγ.nonpos,?_⟩⟩
  have he := funext (hf.solution_independent hi.datum hn hb.folded hγ.nonpos)
  rw [he]
  exact (hr hu hn).2

/-- The exponent condition is imposed only on the datum. Neither the
lifespan nor the constant in the entropy estimate depends on N. -/
theorem very_soft_initial_inverse (hf : Datum f C a L) (hg : TwoGaussians f c C a A)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) (ha : A < 2*a) (hT : 0 < T) :
    ∃ τ ∈ Ioc 0 T, ∃ u c' K s M, u 0 = f ∧ s ∈ Ioo (A/2) a ∧
      LogSolution b γ u τ c' K s A M ∧
      (∀ t ∈ Icc 0 τ, SameMoments (u t) f) ∧
      (∀ q : ℝ → Velocity → ℝ, q 0 = f → Interior b γ q τ → EqOn q u (Icc 0 τ)) ∧
      ∃ R > 0, ∀ (n : ℕ) (hn : 2 ≤ n),
        let X := hf.slice.datum.solution hn hb.folded hγ.nonpos
        WeakMaster b γ f C a (fun t => X t) ∧ FiniteRate X u τ (R/n) := by
  obtain ⟨s,hs,hs'⟩ := exists_between (by linarith only [ha] : A/2 < a)
  obtain ⟨τ,ht,u,c',K,M,hi,hu,hm,he⟩ :=
    fixed_reference hf hg hb hγ ((half_pos hg.exponent).trans hs) hs' hT
  refine ⟨τ,ht,u,c',K,s,M,hi,⟨hs,hs'⟩,hu,hm,he,?_⟩
  subst f
  exact hu.inverse_with_datum hf.slice.datum hb hγ (by linarith only [hs])

/-- The improved short interval also works for an already given solution
whose a priori Gaussian bounds need not satisfy the strict gap. -/
theorem LogSolution.initial_inverse {c' C' a' A' L' : ℝ}
    (hu : LogSolution b γ u T c' C' a' A' L')
    (hf : Datum (u 0) C a L) (hg : TwoGaussians (u 0) c C a A)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) (ha : A < 2*a) (hT : 0 < T) :
    ∃ τ ∈ Ioc 0 T, ∃ R > 0, ∀ (n : ℕ) (hn : 2 ≤ n),
      let X := hu.initial.datum.solution hn hb.folded hγ.nonpos
      WeakMaster b γ (u 0) C' a' (fun t => X t) ∧ FiniteRate X u τ (R/n) := by
  obtain ⟨τ,ht,q,c₀,K,s,M,hi,hs,hq,_⟩ := very_soft_initial_inverse hf hg hb hγ ha hT
  have he : EqOn q u (Icc 0 τ) := fun _ hr =>
    regular_unique hq (restrict_solution hu (Ioc_subset_Icc_self ht)) hb.folded hγ hi hr
  exact ⟨τ,ht,(solution_congr hq he).inverse_with_datum hu.initial.datum hb hγ
    (by linarith only [hs.1])⟩

end FengWangKac.Boltzmann
