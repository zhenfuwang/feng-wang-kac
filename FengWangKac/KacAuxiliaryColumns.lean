import FengWangKac.KacComponentSeparation

/-! # An individual detecting column for every auxiliary row -/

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

variable {d : ℕ}

def auxRow (V : Configuration (d+1)) (i : Fin d) : Noise (d+1) :=
  noiseRow V (i.castSucc,0)

def detector (i : Fin d) : Noise (d+1) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (i.castSucc,Fin.last d,1)

theorem detect_row (V : Configuration (d+1)) (i j : Fin d) :
    detector i (auxRow V j) =
      if j = i then pairNoise (d+1) (V i.castSucc - V (Fin.last d)) 1 0 else 0 := by
  have hi : i.castSucc < Fin.last d := i.isLt
  have hj : j.castSucc < Fin.last d := j.isLt
  change noiseRow V (j.castSucc,0) (i.castSucc,Fin.last d,1) = _
  rw [row_apply,if_pos hi,column_apply]
  by_cases he : j = i
  · subst j
    simp [hi.ne]
  simp [hj.ne,he]

theorem aux_independent (V : Configuration (d+1))
    (h : ∀ i : Fin d, pairNoise (d+1) (V i.castSucc - V (Fin.last d)) 1 0 ≠ 0) :
    LinearIndependent ℝ (auxRow V) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have he := congrArg (detector i) hc
  simp only [map_sum,map_smul,smul_eq_mul,detect_row,map_zero] at he
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] at he
  exact (mul_eq_zero.mp he).resolve_right (h i)

end FengWangKac.KacProcess
