import FengWangKac.ItoMesh

/-! # Indistinguishability for continuous versions on the nonnegative half-line -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {M L : ℝ → Ω → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {u v : ℝ × Ω → E}

open KacProcess.Grid

theorem indistinguishable
    (hm : ∀ᵐ x ∂Q, ContinuousOn (fun t => M t x) (Ici 0))
    (hl : ∀ᵐ x ∂Q, ContinuousOn (fun t => L t x) (Ici 0))
    (he : ∀ t, 0 ≤ t → M t =ᵐ[Q] L t) :
    ∀ᵐ x ∂Q, ∀ t, 0 ≤ t → M t x = L t x := by
  have hg : ∀ᵐ x ∂Q, ∀ n k : ℕ, M (point n k) x = L (point n k) x :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun k => he _ (point_nonneg n k)
  filter_upwards [hm,hl,hg] with x hx hy hz
  intro t ht
  have ht' : Tendsto (fun n => lower n t) atTop (𝓝[Ici 0] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨lower_tendsto ht,Eventually.of_forall fun n => lower_nonneg n t⟩
  have he' : (fun n => M (lower n t) x) = fun n => L (lower n t) x :=
    funext fun n => hz n (index n t)
  have hm' : Tendsto (fun n => M (lower n t) x) atTop (𝓝 (M t x)) :=
    (hx t ht).tendsto.comp ht'
  rw [he'] at hm'
  exact tendsto_nhds_unique hm' ((hy t ht).tendsto.comp ht')

end FengWangKac.Ito
