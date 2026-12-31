import FengWangKac.BoltzmannHSLxmBounded

/-! # Closure under uniform approximation of values and first differentials -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}

variable {a : ℝ → H} {A : Coordinates H E}

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

open Continuation.Viscosity Continuation.Viscosity.Comparison
variable {F G : E → ℝ} {X : Cloud A Ω T C}

structure Cloud.Good (X : Cloud A Ω T C) (F : E → ℝ) : Prop where
  regular : ContDiff ℝ 1 F
  evolves : X.Evolves F

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem Cloud.Evolves.primitive (hf : X.Evolves F) (ht : 0 ≤ t) :
    X.test F t - X.test F 0 = Comparison.primitive (X.response F) t := by
  have hc : ContinuousOn (X.test F) (Ici 0) :=
    fun s hs => (hf.derivative s hs).continuousWithinAt
  exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
    (hc.mono Icc_subset_Ici_self)
    (fun r hr => (hf.derivative r hr.1.le).mono
      (fun _ hs => hr.1.le.trans (le_of_lt hs)))
    ((hf.continuous.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht)).symm

theorem Cloud.Bounded.closed (hX : X.Bounded R D) (hF : ContDiff ℝ 1 F)
    (hh : ∀ ε, 0 < ε → ∃ G, X.Good G ∧ ∀ y, ‖y‖ ≤ R →
      ‖G y-F y‖ ≤ ε ∧ ∀ v, ‖fderiv ℝ G y v - fderiv ℝ F y v‖ ≤ ε*‖v‖) :
    X.Good F := by
  choose g hg h using fun n => hh _ (fraction_range n).1
  have hp (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
      ‖X.response (g n) t - X.response F t‖ ≤ fraction n * D :=
    hX.response_diff ht (hg n).regular hF (fraction_range _).1.le
      (fun y hy => (h n y hy).2)
  have hc := (uniform_halfline _ _ D hp).continuousOn
    (Eventually.of_forall fun n => (hg n).evolves.continuous)
  refine ⟨hF,fun t ht => primitive_on_halfline hc (fun s hs => ?_) ht,hc⟩
  have hu (u : ℝ) (hu : 0 ≤ u) :
      Tendsto (fun n => X.test (g n) u) atTop (𝓝 (X.test F u)) := by
    refine distance_limit (C := 1) fun n => ?_
    rw [mul_one]
    exact hX.test_diff hu (hg n).regular.continuous hF.continuous
      (fun y hy => (h n y hy).1)
  have hv : Tendsto (fun n => Comparison.primitive (X.response (g n)) s) atTop
      (𝓝 (Comparison.primitive (X.response F) s)) := by
    refine distance_limit (C := D*s) fun n => ?_
    rw [← mul_assoc]
    exact integral_distance (hg n).evolves.continuous hc hs (fun t ht => hp n t ht.1)
  exact tendsto_nhds_unique (((hu _ hs).sub (hu _ le_rfl)).congr fun n =>
    (hg n).evolves.primitive hs) hv

end Transport
end FengWangKac.Boltzmann
