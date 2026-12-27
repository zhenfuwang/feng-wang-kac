import FengWangKac.BoltzmannStaticProduct

/-! # Probability of unmarked low-energy inputs from two prescribed packets -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Packets.Static
open JointEntropyPair Sharp Sharp.Rosenthal Sums Matching

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ l D c C a A L B K M R α r s t d δ ε : ℝ}
variable {f g : Velocity → ℝ} {μ : Measure Velocity} {H P Q : Set Velocity}
variable {V : Configuration n} {S U : Set (Configuration n)} {F G : Configuration n → ℝ}
variable {p : Pair} {E : Set Pair} {J : Pair → ℝ} {σ : Direction} {x : Attempt n}

def inputs (K : ℝ) (H P Q : Set Velocity) (i j : Fin n) :=
  (extract i j ⁻¹' (P ×ˢ Q)) \ ((lowEnergy K n)ᶜ ∪ anyHit H n)

theorem inputs_meas (K : ℝ) (hh : MeasurableSet H) (hp : MeasurableSet P)
    (hq : MeasurableSet Q) (i j : Fin n) : MeasurableSet (inputs K H P Q i j) :=
  ((hp.prod hq).preimage (continuous_extract i j).measurable).diff
    ((lowEnergy_sector K n).measurable.compl.union (any_meas hh n))

theorem inputs_mem (hv : V ∈ inputs K H P Q i j) :
    V i ∈ P ∧ V j ∈ Q ∧ V ∈ lowEnergy K n ∧ V ∉ anyHit H n :=
  ⟨hv.1.1,hv.1.2,not_not.mp (fun h => hv.2 (Or.inl h)),fun h => hv.2 (Or.inr h)⟩

theorem inputs_prob (hf : PositiveDensity f) (hg : GaussianDatum f C a)
    (hh : MeasurableSet H) (hp : MeasurableSet P) (hq : MeasurableSet Q) (h : i ≠ j) :
    (velocityLaw f).real P * (velocityLaw f).real Q -
      (exp (-2*(n:ℝ)) + n*(velocityLaw f).real H) ≤
        (law (velocityLaw f) n).real (inputs (tailLevel C a) H P Q i j) := by
  haveI := velocityLaw_prob hf
  let E := extract i j ⁻¹' (P ×ˢ Q)
  let Bad := (lowEnergy (tailLevel C a) n)ᶜ ∪ anyHit H n
  let ρ := law (velocityLaw f) n
  have hb : MeasurableSet Bad :=
    (lowEnergy_sector _ _).measurable.compl.union (any_meas hh n)
  have hu : ρ.real (E ∩ Bad) ≤ exp (-2*(n:ℝ)) + n*(velocityLaw f).real H :=
    (measureReal_mono inter_subset_right).trans ((measureReal_union_le _ _).trans
      (add_le_add (base_tail hf hg n) (any_probability hh n)))
  rw [← pair_probability h hp hq]
  change ρ.real E - _ ≤ ρ.real (E \ Bad)
  linarith [measureReal_inter_add_diff (μ := ρ) (s := E) hb]

theorem two_prob [IsProbabilityMeasure μ] (hh : MeasurableSet H) (n : ℕ) :
    (law μ n).real (two H n) ≤ n * μ.real H :=
  (measureReal_mono (two_subset H n)).trans (any_probability hh n)

end Packets.Static

end FengWangKac.Boltzmann
