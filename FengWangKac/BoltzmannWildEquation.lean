import FengWangKac.BoltzmannMixtureTest
import FengWangKac.BoltzmannWildTime

/-! # The cutoff measure equation for all bounded measurable tests -/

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
variable {ι : Type*} {d : ι → ℝ} {m : ι → Measure Velocity}
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem wild_zero (b : Angular) (μ : Measure Velocity) : wildCurve b μ 0 = μ := by
  ext s hs
  rw [wildCurve,mixture,Measure.sum_apply _ hs,tsum_eq_single 0]
  · simp [wildCoeff,wildTerm]
  intro i hi
  simp [wildCoeff,zero_pow hi]

variable [IsProbabilityMeasure μ]

theorem wild_recurrence (hb : b.Cutoff) (hφ : Measurable φ) (h : ∀ v, ‖φ v‖ ≤ C)
    (n : ℕ) :
    ((n:ℝ)+1) • (∫ v, φ v ∂wildTerm b μ (n+1)) =
      ∑ i : Fin (n+1), ∫ v, φ v ∂gainLaw b (wildTerm b μ i.val) (wildTerm b μ (n-i.val)) := by
  have hm (i : Fin (n+1)) :
      IsProbabilityMeasure (gainLaw b (wildTerm b μ i.val) (wildTerm b μ (n-i.val))) := by
    haveI := wildTerm_prob (μ := μ) hb i.val
    haveI := wildTerm_prob (μ := μ) hb (n-i.val)
    exact gainLaw_prob hb
  rw [wildTerm,mixture_integral (uniformCoeff_nonneg n) (uniformCoeff_sum n) hm hφ h,
    tsum_fintype,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_inv_smul₀ (by positivity : (n:ℝ)+1 ≠ 0) _

theorem wild_integral (hb : b.Cutoff) (hφ : Measurable φ) (h : ∀ v, ‖φ v‖ ≤ C)
    (ht : 0 ≤ t) :
    (∫ v, φ v ∂wildCurve b μ t) =
      wildSum (fun n => ∫ v, φ v ∂wildTerm b μ n) (1-exp (-b.mass*t)) :=
  mixture_integral (wildCoeff_nonneg (wild_time hb ht)) (wildCoeff_sum (wild_time hb ht))
    (wildTerm_prob hb) hφ h

theorem wild_equation [CompleteSpace E] (hb : b.Cutoff) (hφ : Measurable φ)
    (h : ∀ v, ‖φ v‖ ≤ C) (ht : 0 ≤ t) :
    let ρ := wildCurve b μ t
    HasDerivWithinAt (fun s => ∫ v, φ v ∂wildCurve b μ s)
      (b.mass • ((∫ v, φ v ∂gainLaw b ρ ρ) - ∫ v, φ v ∂ρ)) (Ici 0) t := by
  intro ρ
  let a := fun n => ∫ v, φ v ∂wildTerm b μ n
  let G := fun i j => ∫ v, φ v ∂gainLaw b (wildTerm b μ i) (wildTerm b μ j)
  have ha (n) : ‖a n‖ ≤ C := by
    haveI := wildTerm_prob (μ := μ) hb n
    exact prob_integral_bound h
  have hg (i j) : ‖G i j‖ ≤ C := by
    haveI := wildTerm_prob (μ := μ) hb i
    haveI := wildTerm_prob (μ := μ) hb j
    haveI := gainLaw_prob (μ := wildTerm b μ i) (ν := wildTerm b μ j) hb
    exact prob_integral_bound h
  have hd := wild_derivative hb ht ha hg (wild_recurrence hb hφ h)
  have he := gain_mixture_integral hb (wildCoeff_nonneg (wild_time hb ht))
    (wildCoeff_sum (wild_time hb ht)) (wildTerm_prob (μ := μ) hb) hφ h
  unfold ρ
  rw [wild_integral hb hφ h ht,show (∫ v, φ v ∂gainLaw b (wildCurve b μ t)
    (wildCurve b μ t)) = _ from he]
  exact hd.hasDerivWithinAt.congr (fun _ hs => wild_integral hb hφ h hs)
    (wild_integral hb hφ h ht)

end FengWangKac.Boltzmann
