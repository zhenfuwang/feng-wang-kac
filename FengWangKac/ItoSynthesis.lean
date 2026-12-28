import FengWangKac.ItoBlockEmbedding

/-! # The linear synthesis map of an orthonormal auxiliary family -/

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
variable {n : ℕ} {S : Space Ω (EuclideanSpace ℝ (ι ⊕ κ))}
open InnerProductSpace Submodule

def synthesis (B : ι → EuclideanSpace ℝ κ) :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ where
  toFun x := ∑ i, x i • B i
  map_add' x y := by
    simp only [PiLp.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [PiLp.smul_apply,RingHom.id_apply,Finset.smul_sum,smul_eq_mul,mul_smul]

theorem synthesis_inner {B : ι → EuclideanSpace ℝ κ} (hb : Orthonormal ℝ B)
    (x y : EuclideanSpace ℝ ι) :
    ⟪synthesis B x, synthesis B y⟫_ℝ = ⟪x,y⟫_ℝ := by
  change ⟪∑ i, x i • B i, ∑ i, y i • B i⟫_ℝ = _
  rw [hb.inner_sum,PiLp.inner_apply]
  simp only [RCLike.inner_apply']

theorem expand_basis {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : EuclideanSpace ℝ ι →ₗ[ℝ] E) (x : EuclideanSpace ℝ ι) :
    ∑ i, x i • L (EuclideanSpace.basisFun ι ℝ i) = L x := by
  have he := congrArg L ((EuclideanSpace.basisFun ι ℝ).sum_repr x)
  simpa only [map_sum,map_smul,EuclideanSpace.basisFun_repr] using he

end FengWangKac.Ito
