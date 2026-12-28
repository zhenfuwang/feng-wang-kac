import FengWangKac.KacPairSum
import FengWangKac.ItoIndistinguishable

/-! # All-time drift integrability and the coordinate form of the Kac equation -/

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

def PathEquation (X : ℝ → Ω → Configuration N) (I : Integrals N Ω) (x : Ω) : Prop :=
  ∀ (i : Fin N) (l : Fin 3) (t : ℝ), 0 ≤ t →
    IntegrableOn (fun s => systemDrift (X s x) i l) (Set.Ioc 0 t) ∧
    X t x i l = X 0 x i l + (∫ s in Set.Ioc 0 t, systemDrift (X s x) i l) +
      ∑ j ∈ Finset.univ.erase i, ∑ k, I (i,l) j k t x

theorem Sample.drift_paths [IsFiniteMeasure Q] (h : Sample W hn μ Q X) (hc : PairCost W)
    (r : Component N) :
    ∀ᵐ x ∂Q, ∀ t : ℝ, 0 ≤ t →
      IntegrableOn (fun s => systemDrift (X s x) r.1 r.2) (Set.Ioc 0 t) := by
  have he := ae_all_iff.mpr fun n : ℕ =>
    (h.linear_rate hc (entry r.1 r.2)).path_integrable (Nat.cast_nonneg n)
  filter_upwards [he] with x hx
  intro t _
  obtain ⟨n,hn⟩ := exists_nat_gt t
  have hi := (hx n).mono_set (Set.Ioc_subset_Ioc_right hn.le)
  simpa only [action,generator_functional,entry_apply] using hi

variable {I : Integrals N (Ω × Ξ)}

theorem Sample.equation [IsFiniteMeasure Q] [IsFiniteMeasure P]
    (h : Sample W hn μ Q X) (hc : PairCost W)
    (hi : ∀ r, ∀ᵐ x ∂Q.prod P, ContinuousOn (fun t => pairSum I r t x) (Ici 0))
    (he : ∀ r t, 0 ≤ t → coordinatePart (primaryPath Ξ X) r t =ᵐ[Q.prod P] pairSum I r t) :
    ∀ᵐ x ∂Q.prod P, PathEquation (primaryPath Ξ X) I x := by
  have hall := ae_all_iff.mpr fun r : Component N =>
    Ito.indistinguishable (M := coordinatePart (primaryPath Ξ X) r)
      (Measure.quasiMeasurePreserving_fst.ae (h.linear_continuous hc (entry r.1 r.2)))
      (hi r) (he r)
  have hd := ae_all_iff.mpr fun r : Component N => h.drift_paths hc r
  filter_upwards [hall,Measure.quasiMeasurePreserving_fst.ae hd] with x hx hy
  intro i l t ht
  refine ⟨hy (i,l) t ht,?_⟩
  have hz := hx (i,l) t ht
  simp only [coordinatePart,martingalePart,Ito.compensated,observation,entry_apply,
    Ito.driftIntegral,Ito.accum,action,generator_functional,pairSum] at hz
  linarith only [hz]

end FengWangKac.KacProcess
