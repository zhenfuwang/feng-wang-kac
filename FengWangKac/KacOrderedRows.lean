import FengWangKac.KacOrientedNoise
import FengWangKac.KacPairCoefficient

/-! # Expanding the rectangular noise sum into the signed pair sum -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff Topology ENNReal

namespace FengWangKac.KacProcess
open ParticleFisher

variable {N : ℕ} {a : InitialBounds} {W R : RadialWeight N}
variable {f g φ : Configuration N → ℝ} {F G : ℝ → Configuration N → ℝ}
variable {μ ν : Measure (Configuration N)} {t s r c B : ℝ} {A D : Set (Configuration N)}
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {X Y : ℝ → Ω → Configuration N}
variable {hn : 0 < N} {H : Ω → ℝ} {U : Set Ω}
open KacDiffusion Finset Metric Sharp.Difference
variable {z : Velocity} {V : Configuration N} {δ C K D : ℝ}
  {i j : Fin N} {k : Fin 3} {S : Set (Configuration N)}

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem split_entry (V : Configuration N) (r : Component N) (Y : Channel N → E)
    (i j : Fin N) (k : Fin 3) :
    noiseRow V r (i,j,k) • Y (i,j,k) =
      (if r.1 = i then if r.1 < j then pairEntry r j k V • Y (r.1,j,k) else 0 else 0) +
      (if r.1 = j then if i < r.1 then pairEntry r i k V • -Y (i,r.1,k) else 0 else 0) := by
  rw [row_apply]
  by_cases hi : r.1 = i <;> by_cases hj : r.1 = j
  · subst i j
    simp
  · subst i
    by_cases hl : r.1 < j <;> simp [hl,hj,column_apply,pairEntry]
  · subst j
    by_cases hl : i < r.1 <;> simp [hl,hi,column_apply,pairEntry]
  · by_cases hl : i < j <;> simp [hl,hi,hj,column_apply]

theorem ordered_rows (V : Configuration N) (r : Component N) (Y : Channel N → E) :
    ∑ a, noiseRow V r a • Y a =
      ∑ j ∈ Finset.univ.erase r.1, ∑ k, pairEntry r j k V • Ito.oriented Y r.1 j k := by
  let f (j : Fin N) (k : Fin 3) :=
    if r.1 < j then pairEntry r j k V • Y (r.1,j,k) else 0
  let g (i : Fin N) (k : Fin 3) :=
    if i < r.1 then pairEntry r i k V • -Y (i,r.1,k) else 0
  have hf : (∑ i, ∑ j, ∑ k, if r.1 = i then f j k else 0) = ∑ j, ∑ k, f j k := by
    rw [Finset.sum_eq_single r.1]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    simp
  have hg (i : Fin N) : (∑ j, ∑ k, if r.1 = j then g i k else 0) = ∑ k, g i k := by
    rw [Finset.sum_eq_single r.1]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    simp
  simp only [Fintype.sum_prod_type,split_entry,Finset.sum_add_distrib]
  rw [hf]
  have hgs := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => hg i
  rw [hgs,← Finset.sum_add_distrib,Finset.sum_erase_eq_sub (Finset.mem_univ r.1)]
  simp only [Ito.oriented,lt_self_iff_false,if_false,smul_zero,Finset.sum_const_zero,sub_zero]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases lt_trichotomy j r.1 with h|h|h
    · simp [f,g,h,h.not_gt]
    · simp [f,g,h]
    · simp [f,g,h,h.not_gt]

end FengWangKac.KacProcess
