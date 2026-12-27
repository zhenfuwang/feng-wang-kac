import FengWangKac.BoltzmannMaxwellDensity
import FengWangKac.BoltzmannGaussianApproximation
import FengWangKac.BoltzmannWildCovariance

/-! # Gaussian bounds and unit mass for the noncutoff Maxwell density -/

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

variable [IsProbabilityMeasure μ]

theorem maxwellApproximation (h : LaplaceBound μ τ) (ha : 0 < a) (hb : b.Folded)
    (ht : 0 ≤ t) :
    GaussianApproximation (fun ε => wildDensity (angleCut b ε) a μ t)
      (maxwellDensity b a μ t) (smearFloor a τ) (thermalScale a) (1/(2*(a+τ))) (1/(2*a)) := by
  refine ⟨maxwellDensity_limit h ha hb t,?_⟩
  filter_upwards [eventually_good_cut hb] with ε he
  have g := (maxwell_continuum he.cutoff ha h.nonnegative h ht).2.2.1
  exact ⟨g.density _ (right_mem_Icc.mpr ht),g.bounds _ (right_mem_Icc.mpr ht)⟩

theorem maxwellDensity_curve (h : LaplaceBound μ τ) (ha : 0 < a) (hb : b.Folded)
    (hT : 0 ≤ T) :
    GaussianCurve (maxwellDensity b a μ) T (smearFloor a τ) (thermalScale a)
      (1/(2*(a+τ))) (1/(2*a)) :=
  ⟨hT,maxwellDensity_measurable h ha hb,fun _ ht => (maxwellApproximation h ha hb ht.1).density,
    fun _ ht => (maxwellApproximation h ha hb ht.1).bounds⟩

def maxwellLaw (b : Angular) (a : ℝ) (μ : Measure Velocity) (t : ℝ) :=
  velocityLaw (maxwellDensity b a μ t)

theorem maxwellLaw_prob (h : LaplaceBound μ τ) (ha : 0 < a) (hb : b.Folded)
    (ht : 0 ≤ t) : IsProbabilityMeasure (maxwellLaw b a μ t) :=
  velocityLaw_prob (maxwellApproximation h ha hb ht).density

open scoped MeasureTheory

theorem maxwellLaw_zero (h : LaplaceBound μ τ) (ha : 0 < a) (hb : b.Folded) :
    maxwellLaw b a μ 0 = μ ∗ thermalLaw ha := by
  rw [maxwellLaw,maxwellDensity_zero h ha hb]
  exact smear_law ha

theorem wildDensity_law (hb : b.Cutoff) (ha : 0 < a) (ht : 0 ≤ t) :
    velocityLaw (wildDensity b a μ t) = wildCurve b μ t ∗ thermalLaw ha := by
  haveI := wild_prob (μ := μ) hb ht
  rw [wildDensity,smearCurve_eq a _ ht]
  exact smear_law ha

end FengWangKac.Boltzmann
