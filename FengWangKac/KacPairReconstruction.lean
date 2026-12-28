import FengWangKac.KacOrderedRows
import FengWangKac.KacNoiseDirections
import FengWangKac.KacPairIntegrals

/-! # Recovery of each stochastic field from the ordered pair coefficients -/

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
variable {M : ℕ} {hm : 0 < M} {W' : RadialWeight M} {μ' : Measure (Configuration M)}
  {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ} {Z : ℝ → Ξ → Configuration M}

variable {U : Channel N → ℝ × Ω → JointNoise N M} {S : Ito.Space Ω (JointNoise N M)}

theorem Directions.ordered (hd : Directions X Q S U) (r : Component N) (w : ℝ × Ω) :
    (∑ j ∈ Finset.univ.erase r.1, ∑ k,
      pairIntegrand X r j k w • Ito.oriented U r.1 j k w) =
        Ito.leftBlock (Channel M) (rowField X r w) := by
  rw [← hd.recover]
  have he := ordered_rows (Ito.state X w) r (fun a => U a w)
  refine Eq.trans ?_ he.symm
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [pairIntegrand,Ito.oriented]
  split_ifs <;> rfl

def pairSum (I : Integrals N Ω) (r : Component N) (t : ℝ) (x : Ω) :=
  ∑ j ∈ Finset.univ.erase r.1, ∑ k, I r j k t x

theorem Directions.sum_member (hd : Directions X Q S U) {I : Integrals N Ω}
    (hi : ∀ (r : Component N) j k, r.1 ≠ j →
      (fun w => pairIntegrand X r j k w • Ito.oriented U r.1 j k w,I r j k) ∈ S)
    (r : Component N) :
    (Ito.leftBlock (Channel M) ∘ rowField X r,pairSum I r) ∈ S := by
  let p (j : Fin N) (k : Fin 3) : Ito.Pair Ω (JointNoise N M) :=
    (fun w => pairIntegrand X r j k w • Ito.oriented U r.1 j k w,I r j k)
  have he : (∑ j ∈ Finset.univ.erase r.1, ∑ k, p j k) =
      (Ito.leftBlock (Channel M) ∘ rowField X r,pairSum I r) := by
    apply Prod.ext
    · funext w
      simp only [Prod.fst_sum,Finset.sum_apply,p,Function.comp_apply]
      exact hd.ordered r w
    funext t x
    simp only [Prod.snd_sum,Finset.sum_apply,p,pairSum]
  rw [← he]
  exact S.sum_mem fun j hj => S.sum_mem fun k _ => hi r j k (Finset.mem_erase.mp hj).1.symm

end FengWangKac.KacProcess
