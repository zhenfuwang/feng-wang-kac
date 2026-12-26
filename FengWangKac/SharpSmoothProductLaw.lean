import FengWangKac.EmpiricalLaw
import FengWangKac.ParticleFisherSpace
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Product reference measures in coordinates

The particle law with product density equals the independent product
of the one-velocity laws. At one particle, evaluation at zero and
the constant configuration are inverse measure-preserving maps.
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac

variable {f : Velocity → ℝ}

theorem PositiveDensity.tensor_law (hf : PositiveDensity f) (N : ℕ) :
    ParticleFisher.law (tensorDensity (N := N) f) =
      Measure.pi (fun _ : Fin N => (hf.law : Measure Velocity)) := by
  refine (Measure.pi_eq ?_).symm
  intro s hs
  have ht := MeasurableSet.univ_pi hs
  rw [ParticleFisher.law,withDensity_apply _ ht,
    ← ofReal_integral_eq_lintegral_ofReal (tensorDensity_integrable hf.integrable).integrableOn
      (ae_of_all _ fun V => (tensorDensity_pos hf.pos V).le),← integral_indicator ht]
  have he : (Set.univ.pi s).indicator (tensorDensity f) =
      fun V => ∏ i, (s i).indicator f (V i) := by
    funext V
    by_cases hx : V ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i hi =>
        (Set.indicator_of_mem (hx i (Set.mem_univ _)) f).symm
    rw [Set.indicator_of_notMem hx]
    simp only [Set.mem_pi,Set.mem_univ,forall_true_left,not_forall] at hx
    obtain ⟨i,hi⟩ := hx
    exact (Finset.prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi f)).symm
  rw [he,integral_fintype_prod_volume_eq_prod (fun i => (s i).indicator f)]
  have hn (i : Fin N) : 0 ≤ ∫ x, (s i).indicator f x :=
    integral_nonneg (Set.indicator_nonneg fun x _ => (hf.pos x).le)
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hn i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [PositiveDensity.law,ProbabilityMeasure.coe_mk,withDensity_apply _ (hs i),
    integral_indicator (hs i),
    ofReal_integral_eq_lintegral_ofReal hf.integrable.integrableOn
      (ae_of_all _ fun v => (hf.pos v).le)]

theorem PositiveDensity.one_law (hf : PositiveDensity f) :
    MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) Velocity)
      (ParticleFisher.law (tensorDensity f)) (hf.law : Measure Velocity) := by
  rw [hf.tensor_law]
  exact measurePreserving_funUnique _ _

theorem PositiveDensity.singleton_law (hf : PositiveDensity f) :
    MeasurePreserving (fun v : Velocity => fun _ : Fin 1 => v)
      (hf.law : Measure Velocity) (ParticleFisher.law (tensorDensity f)) :=
  hf.one_law.symm _

theorem PositiveDensity.integral_one (hf : PositiveDensity f) (b : Configuration 1 → ℝ) :
    (∫ v, b (fun _ => v) ∂(hf.law : Measure Velocity)) = ∫ x, b x * tensorDensity f x :=
  ((hf.one_law.symm _).integral_comp' b).trans
    (ParticleFisher.integral_law (tensorDensity_integrable hf.integrable)
      (ae_of_all _ fun V => (tensorDensity_pos hf.pos V).le) b)

end FengWangKac
