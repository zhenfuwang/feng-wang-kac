import FengWangKac.BoltzmannGainCriterion

/-! # The inverse-particle refinement for very soft potentials -/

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
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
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

/-- The integrated gain criterion involves only the rate with deflection greater than one. -/
theorem integrated_gain_rate (hu : LogSolution b γ u T c C a A L) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ θ l D)
    (hi : ∀ᵐ t ∂volume.restrict (Ioc 0 T), Integrable (squareGain (largeRate b γ) (u t)))
    (hg : IntervalIntegrable (fun t => gainNorm (largeRate b γ) (u t)) volume 0 T) :
    ∃ K > 0, ∀ {n : ℕ} (hn : 2 ≤ n),
      let X := hu.initial.datum.solution hn hb.folded hγ.nonpos
      WeakMaster b γ (u 0) C a (fun t => X t) ∧ FiniteRate X u T (K/n) := by
  have hf := hu.initial.bounds
  obtain ⟨K,hk,h⟩ := inverse_of_gain_control hf.lower_pos hf.upper_pos hf.decay
    hu.initial.logControl.nonneg hγ hb T A (fun t => gainNorm (largeRate b γ) (u t))
  have hc : GainControl b γ u T (fun t => gainNorm (largeRate b γ) (u t)) :=
    ⟨hg,fun _ _ => sqrt_nonneg _,hi.mono fun _ ht => ⟨ht,le_rfl⟩⟩
  exact ⟨K,hk,fun hn => h hu hc hn⟩

theorem LogSolution.gaussian_gain (hu : LogSolution b γ u T c C a A L)
    (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ θ l D) (hA : A < 2*a) :
    GainControl b γ u T (fun _ => largeFrequency b γ 1 * gaussianGainFactor c C a A (1/2)) := by
  refine ⟨intervalIntegrable_const,fun _ _ => mul_nonneg (largeFrequency_nonneg _ _ one_pos)
    (gaussianGainFactor_nonneg _ _ _ _ _),?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact (hu.slice t (Ioc_subset_Icc_self ht)).square_gain (largeRate_bounded hb hγ) hA

/-- Under the strict comparison of the Gaussian exponents the constant can be
chosen before the solution as well as before the number of particles. -/
theorem very_soft_inverse (hc : 0 < c) (hC : 0 < C) (ha : 0 < a) (hl : 0 ≤ L)
    (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ θ l D) (hA : A < 2*a) (T : ℝ) :
    ∃ K > 0, ∀ {u : ℝ → Velocity → ℝ} (hu : LogSolution b γ u T c C a A L),
      ∀ {n : ℕ} (hn : 2 ≤ n),
      let X := hu.initial.datum.solution hn hb.folded hγ.nonpos
      WeakMaster b γ (u 0) C a (fun t => X t) ∧ FiniteRate X u T (K/n) := by
  obtain ⟨K,hk,h⟩ := inverse_of_gain_control hc hC ha hl hγ hb T A
    (fun _ => largeFrequency b γ 1 * gaussianGainFactor c C a A (1/2))
  exact ⟨K,hk,fun {_} hu {_} hn => h hu (hu.gaussian_gain hγ hb hA) hn⟩

end FengWangKac.Boltzmann
