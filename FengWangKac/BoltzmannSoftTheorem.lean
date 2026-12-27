import FengWangKac.BoltzmannDyadicSum
import FengWangKac.BoltzmannSoftUniqueness
import FengWangKac.BoltzmannParticleLimit

/-! # The soft potential theorem for regular probability solutions -/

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
variable {Z Y : Configuration n → ℝ}
variable {β : Fin n → Fin n → Configuration n → ℝ}
variable {B₀ : ℝ}
open Sums

variable {u' : ℝ → Velocity → ℝ} {T' a' m' L' : ℝ}

/-- No integrability of the total angular cross section is required.
The explicit coefficient uses only the temperature, the two profile
bounds and the angular second moment throughout the soft range. -/
theorem soft_potentials (hb : b.Folded) (hl : -3 < γ) (hγ : γ ≤ 0)
    (hu : SoftSolution b γ u T a m L) (hn : 2 ≤ n) :
    let X := fun t => hu.initial.datum.solution hn hb hγ t
    let C := softCost a m L b.betaTwo + 1
    0 < C ∧ WeakMaster b γ (u 0) (thermalScale a*L) (1/(2*a)) (fun t => X t) ∧
    ∀ t ∈ Icc 0 T, EntropyPair (X t) (tensorDensity (u t)) ∧
      normalizedEntropy (X t) (tensorDensity (u t)) ≤ (exp (C*t)-1)/n := by
  have hp := hu.initial.softCost_pos b.second_pos
  refine ⟨add_pos hp one_pos,hu.initial.datum.weak_master hn hb hl.le hγ,?_⟩
  intro t ht
  rw [div_eq_inv_mul _ (n:ℝ)]
  exact SoftProduction.entropy (soft_production b hl.le hγ a m L) hn hb hl.le hγ hp.le hu ht

theorem soft_unique (hb : b.Folded) (hl : -3 < γ) (hγ : γ ≤ 0)
    (hu : SoftSolution b γ u T a m L) (hu' : SoftSolution b γ u' T' a' m' L')
    (h₀ : u 0 =ᵐ[volume] u' 0) :
    EqOn u u' (Icc 0 (min T T')) := by
  intro t ht
  exact SoftProduction.unique (soft_production b hl.le hγ a m L)
    (soft_production b hl.le hγ a' m' L') hb hl.le hγ
    (hu.initial.softCost_pos b.second_pos).le (hu'.initial.softCost_pos b.second_pos).le
    hu hu' h₀ ⟨ht.1,ht.2.trans (min_le_left _ _)⟩ ⟨ht.1,ht.2.trans (min_le_right _ _)⟩

theorem soft_marginals {d : ℕ} (hb : b.Folded) (hl : -3 < γ) (hγ : γ ≤ 0)
    (hu : SoftSolution b γ u T a m L) (hn : 2 ≤ n) (hd : 0 < d) (hdn : d ≤ n) :
    let X := fun t => hu.initial.datum.solution hn hb hγ t
    let C := softCost a m L b.betaTwo + 1
    ∀ t ∈ Icc 0 T,
      normalizedEntropy (marginalDensity hdn (X t)) (tensorDensity (u t)) ≤ (exp (C*t)-1)/n ∧
      (∫ V, |marginalDensity hdn (X t) V - tensorDensity (u t) V|) ≤
        √(2*d*((exp (C*t)-1)/n)) := by
  intro X C t ht
  have hh := (soft_potentials hb hl hγ hu hn).2.2 t ht
  have hs := (hu.initial.datum.law hn hb hγ ht.1).symmetric
  have hf := (hu.slice t ht).density
  exact ⟨(hs.normalized_marginal hh.1 hf hd hdn).trans hh.2,
    (hs.sharp_pinsker hh.1 hf hd hdn).trans
      (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hh.2 (by positivity)))⟩

end FengWangKac.Boltzmann
