import FengWangKac.ItoDriverModulus

/-! # Continuous versions using only lower grid samples -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {M L : ℝ → Ω → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {u v : ℝ × Ω → E}
variable {S R : Space Ω E} {p q : Pair Ω E}
variable {ι : Type*} [Fintype ι] {U : ι → ℝ × Ω → E} {W : ι → ℝ → Ω → ℝ}
  {H : Ω → ℂ}
open ProbabilityTheory
open scoped NNReal

open KacProcess.Grid

def gridVersion (M : ℝ → Ω → ℝ) (t : ℝ) (x : Ω) :=
  path (fun s => M s x) t

theorem Process.grid (h : Process ℱ M) : Process ℱ (gridVersion M) := by
  apply Process.limit (Y := fun n t => M (lower n t))
  intro n
  have hm : Measurable (lower n) := ((point_mono n).monotone.comp (index_mono n)).measurable
  refine ⟨h.joint.comp ((hm.comp measurable_fst).prodMk measurable_snd),
    fun t ht => (h.adapted _ (lower_nonneg n t)).mono (ℱ.mono (lower_le n ht)) le_rfl,?_⟩
  intro x
  rw [show lower n 0 = 0 from le_antisymm (lower_le n le_rfl) (lower_nonneg _ _),h.zero]

theorem GaussianSteps.version_eq [IsProbabilityMeasure Q] (h : GaussianSteps Q ℱ W)
    (i : ι) (ht : 0 ≤ t) : W i t =ᵐ[Q] gridVersion (W i) t := by
  filter_upwards [fixed (h.fourth i) ht] with x hx
  exact hx.limUnder_eq.symm

theorem GaussianSteps.version_continuous [IsProbabilityMeasure Q] (h : GaussianSteps Q ℱ W)
    (i : ι) : ∀ᵐ x ∂Q, ContinuousOn (fun t => gridVersion (W i) t x) (Ici 0) := by
  filter_upwards [regular (h.fourth i)] with x hx
  exact hx.continuous

end FengWangKac.Ito
