import FengWangKac.KacSamplePath

/-! # Choosing continuous conservative paths on the entire sample space -/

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

theorem select_paths (h : Realization (propagator W hn) μ Q X) (hc : Conservative Q X) :
    ∃ Y, Sample W hn μ Q Y ∧ ∀ t, 0 ≤ t → Y t =ᵐ[Q] X t := by
  classical
  obtain ⟨A,ha,hm,hq⟩ := exists_measurable_superset_of_null (ae_iff.mp hc)
  let Y := fun (t : ℝ) => (Aᶜ).indicator (X (max t 0))
  have hy (t : ℝ) : Measurable (Y t) :=
    (h.measurable _ (le_max_right t 0)).indicator hm.compl
  have he (t : ℝ) (ht : 0 ≤ t) : Y t =ᵐ[Q] X t := by
    filter_upwards [ae_iff.mpr (show Q {x | ¬x ∉ A} = 0 by simpa using hq)] with x hx
    simp [Y,hx,max_eq_left ht]
  have hg (x : Ω) (hx : x ∉ A) :
      ContinuousOn (fun t => X t x) (Ici 0) ∧
        ∀ t, 0 ≤ t → momentumEnergy (X t x) = momentumEnergy (X 0 x) :=
    Classical.byContradiction fun hbad => hx (ha hbad)
  refine ⟨Y,⟨h.modify (fun t _ => hy t) (fun ht => he _ ht),?_,?_,?_⟩,he⟩
  · intro x
    by_cases hx : x ∈ A
    · simp [Y,hx,continuous_const]
    simp only [Y,Set.indicator_of_mem (Set.mem_compl hx)]
    exact (hg x hx).1.comp_continuous (continuous_id.max continuous_const)
      (fun r => show (0:ℝ) ≤ max r 0 from le_max_right r 0)
  · intro t ht
    simp only [Y,max_eq_right ht,max_self]
  intro x t
  by_cases hx : x ∈ A
  · simp [Y,hx]
  simp only [Y,Set.indicator_of_mem (Set.mem_compl hx),max_self]
  exact (hg x hx).2 _ (le_max_right _ _)

end FengWangKac.KacProcess
