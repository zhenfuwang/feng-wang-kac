import FengWangKac.BoltzmannWeakApproximation
import FengWangKac.BoltzmannMaxwellCovariance

/-! # Existence and uniqueness of the conservative noncutoff Maxwell flow -/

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
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}

/-- Conservative Maxwell dynamics for centered density data. -/
structure MaxwellSolution (b : Angular) (f : Velocity → ℝ) (u : ℝ → Velocity → ℝ) : Prop where
  initial : u 0 = f
  density : ∀ t, 0 ≤ t → PositiveDensity (u t)
  equation : MaxwellWeak b (fun t => velocityLaw (u t)) (temperature (velocityLaw f))
  momentum : ∀ t, 0 ≤ t → (∫ v, v ∂velocityLaw (u t)) = 0
  conservation : ∀ t, 0 ≤ t → temperature (velocityLaw (u t)) = temperature (velocityLaw f)

theorem MaxwellSolution.unique (h : MaxwellSolution b f u) (hb : b.Folded)
    (hs : MaxwellWeak b m M) (hm : m 0 = velocityLaw f) (ht : 0 ≤ t) :
    m t = velocityLaw (u t) :=
  hs.unique h.equation hb (by simp only [h.initial,hm]) ht

variable [IsProbabilityMeasure μ]

theorem maxwellLaw_weak (h : LaplaceBound μ τ) (ha : 0 < a) (hb : b.Folded) :
    MaxwellWeak b (maxwellLaw b a μ) (a+temperature μ) := by
  refine MaxwellWeak.of_gaussian_limit (U := fun ε => wildDensity (angleCut b ε) a μ)
    (X := fun ε t => wildCurve (angleCut b ε) μ t ∗ thermalLaw ha)
    hb (add_pos_of_pos_of_nonneg ha h.nonnegative) (fun _ ht => maxwellApproximation h ha hb ht) ?_
  filter_upwards [eventually_good_cut hb] with ε he
  refine ⟨((wild_solution he.cutoff).thermal he.cutoff ha).to_weak he.cutoff ?_ ?_,
    fun _ ht => wildDensity_law he.cutoff ha ht⟩
  · intro t ht
    haveI := wild_prob (μ := μ) he.cutoff ht
    exact ((h.wild he.cutoff ht).smooth ha).finite_energy
  exact fun _ ht => (h.wild_temperature he.cutoff ha ht).le

theorem maxwell_solution (h : LaplaceBound μ τ) (ha : 0 < a) (hb : b.Folded) :
    MaxwellSolution b (smear a μ) (maxwellDensity b a μ) := by
  have he : temperature (velocityLaw (smear a μ)) = a+temperature μ := by
    rw [← maxwellDensity_zero h ha hb]
    exact maxwellLaw_temperature h ha hb le_rfl
  refine ⟨maxwellDensity_zero h ha hb,fun _ ht => (maxwellApproximation h ha hb ht).density,
    ?_,fun _ ht => maxwellLaw_centered h ha hb ht,?_⟩
  · rw [he]
    exact maxwellLaw_weak h ha hb
  intro t ht
  rw [he]
  exact maxwellLaw_temperature h ha hb ht

end FengWangKac.Boltzmann
