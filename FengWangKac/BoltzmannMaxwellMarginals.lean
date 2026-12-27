import FengWangKac.BoltzmannMaxwellTheorem
import FengWangKac.BoltzmannBKWTheorem
import FengWangKac.NormalizedMarginal

/-! # Time-uniform strong propagation of chaos for all Maxwell marginals -/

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

theorem UniformEntropy.marginal {X : ℝ → Configuration n → ℝ} {j : ℕ}
    (h : UniformEntropy X u K) (ht : 0 ≤ t)
    (he : ExchangeableDensity (X t)) (hp : PositiveDensity (u t)) (hj : 0 < j) (hjn : j ≤ n) :
    let G := marginalDensity hjn (X t)
    normalizedEntropy G (tensorDensity (u t)) ≤ K/(n:ℝ) ∧
      (∫ V, |G V - tensorDensity (u t) V|) ≤ √(2*K*(j:ℝ)/n) := by
  refine ⟨(he.normalized_marginal (h.finite t ht) hp hj hjn).trans (h.pointwise t ht),
    (he.sharp_pinsker (h.finite t ht) hp hj hjn).trans (sqrt_le_sqrt ?_)⟩
  exact (mul_le_mul_of_nonneg_left (h.pointwise t ht) (by positivity : 0 ≤ 2*(j:ℝ))).trans_eq
    (by ring)

theorem UniformEntropy.marginal_sup {X : ℝ → Configuration n → ℝ} {j : ℕ}
    (h : UniformEntropy X u K) (he : ∀ t, 0 ≤ t → ExchangeableDensity (X t))
    (hp : ∀ t, 0 ≤ t → PositiveDensity (u t)) (hj : 0 < j) (hjn : j ≤ n) :
    sSup ((fun t => ∫ V, |marginalDensity hjn (X t) V - tensorDensity (u t) V|) '' Ici 0)
      ≤ √(2*K*(j:ℝ)/n) := by
  refine csSup_le ⟨_,0,left_mem_Ici,rfl⟩ ?_
  rintro _ ⟨t,ht,rfl⟩
  exact (h.marginal ht (he _ ht) (hp _ ht) hj hjn).2

theorem maxwell_marginals (ha : 0 < a) (hτ : 0 ≤ τ) (hs : τ < a/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ {μ : Measure Velocity} [IsProbabilityMeasure μ],
      ∀ h : LaplaceBound μ τ, ∀ {b : Angular}, ∀ hb : b.Folded,
      ∀ {n j : ℕ}, ∀ hn : 2 ≤ n, 0 < j → ∀ hjn : j ≤ n,
        let X := (h.datum ha hτ).solution hn hb (le_refl 0)
        sSup ((fun t => ∫ V, |marginalDensity hjn (X t) V -
          tensorDensity (maxwellDensity b a μ t) V|) '' Ici 0) ≤ √(2*K*(j:ℝ)/n) := by
  obtain ⟨K,hK,hu⟩ := maxwell_molecules ha hτ hs
  refine ⟨K,hK,?_⟩
  intro μ _ h b hb n j hn hj hjn X
  exact ((hu h hb).2 hn).1.marginal_sup
    (fun _ ht => ((h.datum ha hτ).law hn hb (le_refl 0) ht).symmetric)
    (hu h hb).1.density hj hjn

theorem BKW.marginals {j : ℕ} (h : BKW.Admissible r) (hb : b.Folded)
    (hn : 2 ≤ n) (hj : 0 < j) (hjn : j ≤ n) :
    let X := h.datum.solution hn hb (le_refl 0)
    sSup ((fun t => ∫ V, |marginalDensity hjn (X t) V -
      tensorDensity (BKW.curve r b t) V|) '' Ici 0) ≤ √(2*BKW.rateConstant r*(j:ℝ)/n) := by
  intro X
  exact (BKW.uniform_rate h hb hn).2.2.marginal_sup
    (fun _ ht => (h.datum.law hn hb (le_refl 0) ht).symmetric) (h.solution hb).density hj hjn

end FengWangKac.Boltzmann
