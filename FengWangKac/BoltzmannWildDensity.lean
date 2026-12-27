import FengWangKac.BoltzmannSmearEvolution

/-! # The Gaussian convolution is a global solution in the cutoff density class -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p q : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open Sums
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}

namespace MeasureEquation

theorem smear_solves (h : MeasureEquation b m) (hb : b.Cutoff) (ha : 0 < a) (T : ℝ) :
    SolvesCutoff (full b 0) (smearCurve a m) T := by
  let u := smearCurve a m
  let D := smearDerivative b a m
  have hh : MeasurableSet {p : ℝ × Velocity | Q (full b 0) (u p.1) (u p.1) p.2 = D p.1 p.2} :=
    measurableSet_eq_fun (measurable_Q _ (h.measurable_smear ha)) (h.measurable_rate hb ha)
  have hp : ∀ᵐ v ∂volume, ∀ᵐ t ∂volume, Q (full b 0) (u t) (u t) v = D t v := by
    apply (Measure.ae_ae_comm hh).mp
    filter_upwards with t
    haveI := h.prob _ (le_max_right t 0)
    exact smear_operator hb ha
  filter_upwards [hp] with v hv t ht
  have he : (∫ r in (0:ℝ)..t, D r v) = u t v - u 0 v := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (h.smear_time ha v).continuousOn ?_ ((h.rate_time hb ha v).intervalIntegrable _ _)
    exact fun r hr => (h.smear_differential ha hr.1.le v).hasDerivAt (Ici_mem_nhds hr.1)
  have hi : (∫ r in (0:ℝ)..t, Q (full b 0) (u r) (u r) v) = ∫ r in (0:ℝ)..t, D r v :=
    intervalIntegral.integral_congr_ae (hv.mono fun _ hr _ => hr)
  exact (add_eq_of_eq_sub' (hi.trans he)).symm

theorem gaussian_curve (h : MeasureEquation b m) (hb : b.Cutoff) (ha : 0 < a) (ht : 0 ≤ τ)
    (h₀ : LaplaceBound (m 0) τ) (hT : 0 ≤ T) :
    GaussianCurve (smearCurve a m) T (smearFloor a τ) (thermalScale a) (1/(2*(a+τ))) (1/(2*a)) := by
  refine ⟨hT,h.measurable_smear ha,?_,?_⟩
  · intro t ht'
    haveI := h.prob t ht'.1
    rw [smearCurve_eq a m ht'.1]
    exact smear_density ha _
  intro t ht'
  haveI := h.prob t ht'.1
  rw [smearCurve_eq a m ht'.1]
  exact (h.laplace hb h₀ ht'.1).smear_bounds ha ht

end MeasureEquation

def wildDensity (b : Angular) (a : ℝ) (μ : Measure Velocity) :=
  smearCurve a (wildCurve b μ)

theorem wildDensity_zero (b : Angular) (a : ℝ) (μ : Measure Velocity) :
    wildDensity b a μ 0 = smear a μ := by
  rw [wildDensity,smearCurve,max_self,wild_zero]

theorem maxwell_continuum [IsProbabilityMeasure μ] (hb : b.Cutoff) (ha : 0 < a)
    (ht : 0 ≤ τ) (hμ : LaplaceBound μ τ) (hT : 0 ≤ T) :
    let u := wildDensity b a μ
    u 0 = smear a μ ∧ SolvesCutoff (full b 0) u T ∧
      GaussianCurve u T (smearFloor a τ) (thermalScale a) (1/(2*(a+τ))) (1/(2*a)) ∧
      ∀ t, 0 ≤ t → ∃ hf : PositiveDensity (u t),
        (hf.law : Measure Velocity) = wildCurve b (μ ∗ thermalLaw ha) t ∧
        LaplaceBound (hf.law : Measure Velocity) (a+τ) := by
  intro u
  have h := wild_solution (μ := μ) hb
  refine ⟨wildDensity_zero _ _ _,h.smear_solves hb ha T,
    h.gaussian_curve hb ha ht (by rwa [wild_zero]) hT,?_⟩
  intro t ht'
  haveI := h.prob _ ht'
  unfold u wildDensity
  rw [smearCurve_eq a _ ht']
  exact ⟨smear_density ha _,(smear_law ha).trans (wild_factor hb ha ht').symm,
    (hμ.wild hb ht').smear ha⟩

end FengWangKac.Boltzmann
