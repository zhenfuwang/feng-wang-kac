import FengWangKac.ItoTestExtension
import FengWangKac.KacCompensatedSound

/-! # Orthogonal noise blocks for two independent systems -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}
variable {ℱ : Filtration ℝ mΩ} {H G : Ω → ℂ} {Y Z : ℝ → Ω → ℂ} {u v : ℝ × Ω → ℂ}
variable {Ξ : Type*} [mΞ : MeasurableSpace Ξ] {R : Measure Ξ}
  {𝒢 : Filtration ℝ mΞ} {U : ℝ → Ξ → ℂ} {d : ℝ × Ξ → ℂ}
  {K : Ω × Ξ → ℂ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {p p' : Pair Ω (EuclideanSpace ℝ ι)} {q q' : Pair Ξ (EuclideanSpace ℝ κ)}

def block (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) : EuclideanSpace ℝ (ι ⊕ κ) :=
  WithLp.toLp 2 (Sum.elim x y)

theorem block_norm (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    ‖block x y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq,Fintype.sum_sum_type]
  rfl

theorem block_inner (x x' : EuclideanSpace ℝ ι) (y y' : EuclideanSpace ℝ κ) :
    ⟪block x y, block x' y'⟫_ℝ = ⟪x,x'⟫_ℝ + ⟪y,y'⟫_ℝ := by
  simp only [PiLp.inner_apply,Fintype.sum_sum_type]
  rfl

theorem block_linear (x x' : EuclideanSpace ℝ ι) (y y' : EuclideanSpace ℝ κ) (c : ℝ) :
    block (x + c • x') (y + c • y') = block x y + c • block x' y' := by
  ext (i|i) <;> rfl

omit [Fintype ι] [Fintype κ] in
theorem block_continuous :
    Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ => block p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  cases i with
  | inl i => exact (PiLp.continuous_apply 2 _ i).comp continuous_fst
  | inr i => exact (PiLp.continuous_apply 2 _ i).comp continuous_snd

end FengWangKac.Ito
