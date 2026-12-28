import FengWangKac.KacProcessRecordErase

/-! # A finite table of joint event and configuration laws -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace FengWangKac.KacProcess

variable {E : Type*} [MeasurableSpace E] {ρ μ ν η : Measure E}
variable {t s r : ℝ} {A D : Set E}

open scoped Classical
variable {P : Propagator ρ} {I J S : Finset (Observation E)} {i j : Observation E}

/-- The argument is a set of answer patterns. Each value is a measure
on the configuration space, retaining the current particle positions. -/
structure Table (ρ : Measure E) where
  get : Set (Answers E) → Measure E
  empty : get ∅ = 0
  union : ∀ A B, Disjoint A B → get (A ∪ B) = get A + get B
  bound : ∀ A, get A ≤ ρ

namespace Table

def seed (hm : μ ≤ ρ) : Table ρ where
  get A := if (fun _ => false) ∈ A then μ else 0
  empty := by simp
  union A B hd := by
    by_cases ha : (fun _ => false) ∈ A
    · have hb := Set.disjoint_left.mp hd ha
      simp [ha,hb]
    simp [ha]
  bound _ := by split <;> first | exact hm | exact bot_le

def advance (M : Table ρ) (P : Propagator ρ) (ht : 0 ≤ t) : Table ρ where
  get A := P.act t (M.get A)
  empty := by rw [M.empty,P.vanish ht]
  union A B hd := by
    rw [M.union A B hd]
    exact P.add (by rw [← M.union A B hd];exact M.bound _) ht
  bound A := P.bound (M.bound A) ht

/-- Correct residual laws for every subcollection of affirmative answers. -/
def Fits (M : Table ρ) (P : Propagator ρ) (μ : Measure E)
    (S : Finset (Observation E)) (t : ℝ) : Prop :=
  ∀ ⦃I ν⦄, I ⊆ S → Record P μ I t ν → M.get (yes I) = ν

theorem Fits.advance {M : Table ρ} (h : M.Fits P μ S s) (hm : μ ≤ ρ)
    (hs : 0 ≤ s) (hst : s ≤ t) (hi : ∀ i ∈ S, i.time ≤ s) :
    (M.advance P (sub_nonneg.mpr hst)).Fits P μ S t := by
  intro I ν hI hν
  obtain ⟨η,hη,he⟩ := hν.factor hm hs hst (fun i h => hi i (hI h))
  exact (congrArg (P.act (t-s)) (h hI hη)).trans he.symm

end Table

end FengWangKac.KacProcess
