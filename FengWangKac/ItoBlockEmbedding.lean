import FengWangKac.ItoRowProjection
import FengWangKac.ItoBlockLinear

/-! # The two canonical isometries of the orthogonal noise sum -/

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

def leftBlock (κ : Type*) [Fintype κ] :
    EuclideanSpace ℝ ι →ₗᵢ[ℝ] EuclideanSpace ℝ (ι ⊕ κ) where
  toFun x := block x 0
  map_add' x y := by ext (i|i) <;> simp [block]
  map_smul' c x := by ext (i|i) <;> simp [block]
  norm_map' x := by
    have h := block_norm x (0 : EuclideanSpace ℝ κ)
    simp only [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

def rightBlock (ι : Type*) [Fintype ι] :
    EuclideanSpace ℝ κ →ₗᵢ[ℝ] EuclideanSpace ℝ (ι ⊕ κ) where
  toFun y := block 0 y
  map_add' x y := by ext (i|i) <;> simp [block]
  map_smul' c x := by ext (i|i) <;> simp [block]
  norm_map' y := by
    have h := block_norm (0 : EuclideanSpace ℝ ι) y
    simp only [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem block_eq (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    block x y = leftBlock κ x + rightBlock ι y := by
  change block x y = block x 0 + block 0 y
  ext (i|i) <;> simp [block]

end FengWangKac.Ito
