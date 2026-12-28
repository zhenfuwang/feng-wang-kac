import FengWangKac.KacNoiseSpace
import FengWangKac.ItoContinuousIntegral

/-! # Antisymmetric extension of the independent noise channels -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {M L : ℝ → Ω → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {u v : ℝ × Ω → E}
variable {S R : Space Ω E} {p q : Pair Ω E}

open KacProcess
variable {N : ℕ} {i j : Fin N} {U : Channel N → ℝ × Ω → E}
    {B : Channel N → ℝ → Ω → ℝ}

/-- For i < j use the forward channel. Reversing its order changes its sign. -/
def oriented {A : Type*} [Neg A] [Zero A] (Y : Channel N → A) (i j : Fin N) (k : Fin 3) : A :=
  if i < j then Y (i,j,k) else if j < i then -Y (j,i,k) else 0

theorem oriented_swap {A : Type*} [AddGroup A] (Y : Channel N → A) (i j : Fin N) (k : Fin 3) :
    oriented Y j i k = -oriented Y i j k := by
  rcases lt_trichotomy i j with h|h|h
  · simp [oriented,h,h.not_gt]
  · simp [oriented,h]
  · simp [oriented,h,h.not_gt]

omit [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace E]

omit mΩ in
theorem oriented_member (hp : ∀ a, (U a,B a) ∈ S) (i j : Fin N) (k : Fin 3) :
    (oriented U i j k,oriented B i j k) ∈ S := by
  unfold oriented
  split
  · exact hp _
  split
  · exact S.neg_mem (hp _)
  exact S.zero_mem

omit [NormedSpace ℝ E] in
theorem oriented_unit (hu : ∀ a, UnitField Q (U a)) (hne : i ≠ j) (k : Fin 3) :
    UnitField Q (oriented U i j k) := by
  rcases lt_or_gt_of_ne hne with h|h
  · simpa only [oriented,if_pos h] using hu (i,j,k)
  simp only [oriented,if_neg h.not_gt,if_pos h]
  intro T ht
  filter_upwards [hu (j,i,k) T ht] with w hw
  rw [Pi.neg_apply,norm_neg,hw]

end FengWangKac.Ito
