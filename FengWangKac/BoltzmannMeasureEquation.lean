import FengWangKac.BoltzmannWildEquation
import FengWangKac.BoltzmannGainVariation
import FengWangKac.BoltzmannFamilyMaximum

/-! # The cutoff Maxwell equation on probability measures and its time variation -/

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
variable {P Q : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}

def meanTest (μ : Measure Velocity) (P : Velocity → ℝ) := ∫ v, P v ∂μ

abbrev UnitTest := {φ : Velocity → ℝ // Measurable φ ∧ ∀ v, ‖φ v‖ ≤ 1}

theorem VariationBound.eq [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : VariationBound μ ν 0) : μ = ν := by
  ext s hs
  have hm : Measurable (s.indicator (fun _ => (1:ℝ))) := measurable_const.indicator hs
  have hu (v) : ‖s.indicator (fun _ => (1:ℝ)) v‖ ≤ 1 := by
    by_cases hv : v ∈ s <;> simp [hv]
  have he := le_antisymm (sub_nonpos.mp (h _ hm hu)) (sub_nonpos.mp (h.symm _ hm hu))
  simp only [integral_indicator_const (1:ℝ) hs,smul_eq_mul,mul_one] at he
  exact (measureReal_eq_measureReal_iff (measure_ne_top μ s) (measure_ne_top ν s)).mp he

structure MeasureEquation (b : Angular) (m : ℝ → Measure Velocity) : Prop where
  prob : ∀ t, 0 ≤ t → IsProbabilityMeasure (m t)
  derivative : ∀ P : UnitTest, ∀ t, 0 ≤ t →
    HasDerivWithinAt (fun s => meanTest (m s) P.val)
      (b.mass*(meanTest (gainLaw b (m t) (m t)) P.val - meanTest (m t) P.val)) (Ici 0) t

theorem wild_solution [IsProbabilityMeasure μ] (hb : b.Cutoff) :
    MeasureEquation b (wildCurve b μ) :=
  ⟨fun _ ht => wild_prob hb ht,fun P _ ht => wild_equation hb P.property.1 P.property.2 ht⟩

namespace MeasureEquation

theorem continuous (h : MeasureEquation b m) (P : UnitTest) :
    ContinuousOn (fun s => meanTest (m s) P.val) (Ici 0) :=
  fun _ ht => (h.derivative P _ ht).continuousWithinAt

theorem variation (h : MeasureEquation b m) (hb : b.Cutoff) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    VariationBound (m t) (m s) (2*b.mass*‖t-s‖) := by
  intro P hP hu
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => meanTest (m r) P)
    (f' := fun r => b.mass*(meanTest (gainLaw b (m r) (m r)) P - meanTest (m r) P))
    (C := 2*b.mass) (h.derivative ⟨P,hP,hu⟩) ?_ hs ht
  intro r hr
  haveI := h.prob r hr
  haveI := gainLaw_prob (μ := m r) (ν := m r) hb
  have h₁ : ‖meanTest (gainLaw b (m r) (m r)) P‖ ≤ 1 := prob_integral_bound hu
  have h₂ : ‖meanTest (m r) P‖ ≤ 1 := prob_integral_bound hu
  rw [norm_mul,Real.norm_of_nonneg hb.mass_pos.le,mul_comm 2]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    ((add_le_add h₁ h₂).trans_eq (by norm_num))) hb.mass_pos.le

end MeasureEquation

end FengWangKac.Boltzmann
