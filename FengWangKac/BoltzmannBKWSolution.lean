import FengWangKac.BoltzmannBKWDerivative
import FengWangKac.BoltzmannCutoffWeakIdentity
import FengWangKac.BoltzmannMaxwellSolution

/-! # The conservative Bobylev–Krook–Wu solution for singular Maxwell kernels -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann.BKW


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
variable {x₁ y₁ : ℝ}

namespace Admissible

theorem operator_continuous (h : Admissible r) (hb : b.Cutoff) (v : Velocity) :
    ContinuousOn (fun t => Q (full b 0) (curve r b t) (curve r b t) v) (Ici 0) := by
  let R := fun T => b.betaTwo * linearTerm T^2 * thermal T 0 v * quartic T v
  have hc (T : ℝ) (ht : 0 < T) : ContinuousAt R T := by
    have hh := (thermal_derivative ht v).continuousAt
    have hl := (linear_derivative ht).continuousAt
    exact ((continuousAt_const.mul (hl.pow 2)).mul hh).mul (by unfold quartic; fun_prop)
  refine ContinuousOn.congr (f := fun t => R (temp r b t)) ?_ ?_
  · exact fun t ht => ((hc _ (h.evolves b ht).pos).comp
      (temp_derivative r b t).continuousAt).continuousWithinAt
  exact fun _ ht => operator (h.evolves b ht) hb v

theorem solves (h : Admissible r) (hb : b.Cutoff) (T : ℝ) :
    SolvesCutoff (full b 0) (curve r b) T := by
  filter_upwards with v t ht
  have hi : IntervalIntegrable (fun s => Q (full b 0) (curve r b s) (curve r b s) v)
      volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact (h.operator_continuous hb v).mono Icc_subset_Ici_self
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun s => curve r b s v) ht.1
    (fun s hs => (differential h hb hs.1 v).continuousAt.continuousWithinAt)
    (fun s hs => differential h hb hs.1.le v) hi
  exact (add_eq_of_eq_sub' he).symm

theorem weak_cutoff (h : Admissible r) (hb : b.Cutoff) :
    MaxwellWeak b (fun t => velocityLaw (curve r b t)) 1 := by
  refine maxwell_weak_of_gaussian hb (fun _ ht => h.gaussian b ht) (fun T _ => h.solves hb T)
    ?_ (fun _ ht => (h.evolves b ht).temperature_one.le)
  intro t ht
  exact Integrable.of_integral_ne_zero ((h.evolves b ht).energy.trans_ne (by norm_num))

theorem approximation (h : Admissible r) (hb : b.Folded) (ht : 0 ≤ t) :
    GaussianApproximation (fun ε => curve r (angleCut b ε) t) (curve r b t)
      (lowerScale r) (upperScale r) (1/(2*2)) (1/(2*r)) := by
  rw [show (1:ℝ)/(2*2)=1/4 by norm_num]
  refine ⟨curve_limit h hb ht,Eventually.of_forall fun ε => ?_⟩
  exact ⟨(h.evolves _ ht).positive,density_bounds h (h.evolves _ ht) (h.lower _ ht)⟩

theorem solution (h : Admissible r) (hb : b.Folded) :
    MaxwellSolution b (density r) (curve r b) := by
  refine ⟨curve_zero r b,fun _ ht => (h.evolves b ht).positive,?_,
    fun _ ht => (h.evolves b ht).centered,fun _ ht =>
      (h.evolves b ht).temperature_one.trans h.temperature_one.symm⟩
  rw [h.temperature_one]
  refine MaxwellWeak.of_gaussian_limit (U := fun ε => curve r (angleCut b ε))
    (X := fun ε t => velocityLaw (curve r (angleCut b ε) t)) hb two_pos
    (fun _ ht => h.approximation hb ht) ?_
  exact (eventually_good_cut hb).mono fun ε he => ⟨h.weak_cutoff he.cutoff,fun _ _ => rfl⟩

end Admissible

end FengWangKac.Boltzmann.BKW
