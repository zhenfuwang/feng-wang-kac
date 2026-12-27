import FengWangKac.BoltzmannWeakTimeLimit

/-! # A cutoff construction criterion for Gaussian dominated Maxwell solutions -/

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

theorem MaxwellWeak.of_gaussian_limit
    {U : ℝ → ℝ → Velocity → ℝ} {X : ℝ → ℝ → Measure Velocity}
    (hb : b.Folded) (ha : 0 < a)
    (hg : ∀ t, 0 ≤ t → GaussianApproximation (fun ε => U ε t) (u t) c C (1/(2*a)) A)
    (hs : ∀ᶠ ε in 𝓝[>] (0:ℝ), MaxwellWeak (angleCut b ε) (X ε) M ∧
      ∀ t, 0 ≤ t → velocityLaw (U ε t) = X ε t) :
    MaxwellWeak b (fun t => velocityLaw (u t)) M := by
  have hi := (thermal_proxy ha).integrable_energy
  refine ⟨fun t ht => velocityLaw_prob (hg t ht).density,?_,?_,?_⟩
  · intro t ht
    exact (hg t ht).bounds.thermal_test ha (hg t ht).density (by fun_prop) hi
  · intro t ht
    refine le_of_tendsto (((hg t ht).thermal ha (by fun_prop) hi).div_const 3) ?_
    filter_upwards [hs] with ε he
    rw [he.2 t ht]
    exact he.1.bound t ht
  intro ψ K hψ t ht
  refine weak_time_limit (X := X) hb (hs.mono fun _ he => he.1) hψ ?_ ?_ ht
  · intro s h
    have hm := hψ.smooth.continuous.measurable
    have hp : Integrable ψ (thermalLaw ha) :=
      (integrable_const K).mono' hm.aestronglyMeasurable (ae_of_all _ hψ.value)
    refine ((hg s h).thermal ha hm hp).congr' ?_
    filter_upwards [hs] with ε he
    rw [he.2 s h]
    rfl
  intro s h
  refine ((hg s h).weak_rate ha hb hψ).congr' ?_
  filter_upwards [hs] with ε he
  rw [he.2 s h]

end FengWangKac.Boltzmann
