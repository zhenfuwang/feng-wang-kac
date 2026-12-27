import FengWangKac.BoltzmannLocalExistence

/-! # Uniqueness and inverse-particle entropy estimates on the constructed interval -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

open Sums Higher HigherBernstein Bernstein
open scoped ContDiff

variable {P A B : Velocity → ℝ} {I J K : Word} {i j : Fin 3}
variable {n k : ℕ} {x : Spin} {L₀ K₀ Λ : ℝ}
variable {ρ : Measure ℝ} {δ : ℝ}

theorem RegularEvolution.unique (E : RegularEvolution b γ a g) (hb : b.Folded)
    (hγ : VerySoft γ) {u : ℝ → Velocity → ℝ} {a' : ℝ}
    (hu : SoftSolution b γ u T a' m L) (h₀ : g =ᵐ[volume] u 0) :
    EqOn E.u u (Icc 0 (min E.T T)) :=
  soft_unique hb hγ.1 (hγ.2.trans (by norm_num)) E.solution hu (by rw [E.initial]; exact h₀)

/-- A common solution, time interval and entropy constant for every particle count. -/
theorem local_entropy (hb : PowerAngles b β ν θ c C) (hγ : VerySoft γ)
    (ha : 0 < a) (hm : ∫ v, dressed a f v = 1)
    (hp : ∃ m > 0, ∀ v, m ≤ f v) (hs : ContDiff ℝ 3 f)
    (hd : ∀ I : Word, I.length ≤ 3 → ∃ B : ℝ, ∀ v, |partialD I f v| ≤ B) :
    ∃ E : RegularEvolution b γ a (dressed a f), ∃ K > 0,
      ∀ n : ℕ, 2 ≤ n → ∃ X : ℝ → State n,
        WeakMaster b γ (dressed a f) (thermalScale a*E.L) (1/(2*a)) (fun t => X t) ∧
        ∀ t ∈ Icc 0 E.T, EntropyPair (X t) (tensorDensity (E.u t)) ∧
          normalizedEntropy (X t) (tensorDensity (E.u t)) ≤ (exp (K*t)-1)/n ∧
          ∀ k : ℕ, 0 < k → ∀ hkn : k ≤ n,
            normalizedEntropy (marginalDensity hkn (X t)) (tensorDensity (E.u t)) ≤
              (exp (K*t)-1)/n ∧
            (∫ V, |marginalDensity hkn (X t) V - tensorDensity (E.u t) V|) ≤
              √(2*k*((exp (K*t)-1)/n)) := by
  obtain ⟨E⟩ := local_existence hb hγ ha hm hp hs hd
  have h₀ : γ ≤ 0 := hγ.2.trans (by norm_num)
  have he {n : ℕ} (hn : 2 ≤ n) := soft_potentials hb.folded hγ.1 h₀ E.solution hn
  refine ⟨E,softCost a E.m E.L b.betaTwo + 1,(he (n := 2) le_rfl).1,fun n hn => ?_⟩
  refine ⟨E.solution.initial.datum.solution hn hb.folded h₀,?_,fun t ht => ?_⟩
  · exact Eq.mp (congrArg (fun g => WeakMaster b γ g (thermalScale a*E.L) (1/(2*a))
      (fun t => E.solution.initial.datum.solution hn hb.folded h₀ t)) E.initial) (he hn).2.1
  have hx := (he hn).2.2 t ht
  exact ⟨hx.1,hx.2,fun _ hk hkn =>
    soft_marginals hb.folded hγ.1 h₀ E.solution hn hk hkn t ht⟩

end FengWangKac.Boltzmann
