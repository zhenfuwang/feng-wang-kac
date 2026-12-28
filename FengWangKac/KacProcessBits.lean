import FengWangKac.KacProcessAnswerLaw
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # A probability determining family on countable binary codes -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace FengWangKac.KacProcess

variable {E : Type*} [MeasurableSpace E] {ρ μ ν η : Measure E}
variable {t s r : ℝ} {A D : Set E}

open scoped Classical
variable {P : Propagator ρ} {I J S : Finset (Observation E)} {i j : Observation E}

open MeasurableSpace

def bits (L : Finset ℕ) : Set (ℕ → Bool) := {x | ∀ n ∈ L, x n = true}

theorem bits_insert (n : ℕ) (L : Finset ℕ) :
    bits (insert n L) = {x | x n = true} ∩ bits L := by
  ext
  simp [bits]

theorem measurable_bits (L) : MeasurableSet (bits L) := by
  induction L using Finset.induction with
  | empty => simp [bits]
  | insert n L _ h =>
    rw [bits_insert]
    exact ((show Measurable (fun ω : ℕ → Bool => ω n) from measurable_pi_apply n)
      (measurableSet_singleton true)).inter h

theorem bits_generate :
    (inferInstance : MeasurableSpace (ℕ → Bool)) = generateFrom (range bits) := by
  refine le_antisymm ?_ (generateFrom_le ?_)
  · refine iSup_le fun i => ?_
    rw [← measurable_iff_comap_le]
    apply measurable_to_bool
    refine measurableSet_generateFrom ?_
    exact ⟨{i},by ext; simp [bits]⟩
  · rintro _ ⟨L,rfl⟩
    exact measurable_bits L

theorem bits_system : IsPiSystem (range bits) := by
  rintro _ ⟨L,rfl⟩ _ ⟨M,rfl⟩ _
  refine ⟨L ∪ M,?_⟩
  ext x
  simp [bits,or_imp,forall_and]

theorem bits_ext {m n : Measure (ℕ → Bool)} [IsFiniteMeasure m]
    (h : ∀ L, m (bits L) = n (bits L)) : m = n := by
  refine ext_of_generate_finite _ bits_generate bits_system ?_ ?_
  · rintro _ ⟨L,rfl⟩
    exact h L
  · simpa [bits] using h ∅

end FengWangKac.KacProcess
