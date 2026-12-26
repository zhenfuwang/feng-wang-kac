import FengWangKac.LandauFrame
import FengWangKac.HigherContraction
import FengWangKac.LandauFluxEquivalenceFrame

/-!
# The Landau equation in nondivergence form

The equation is stated with the entries of the actual convolved Coulomb
matrix. Its classical solutions are exactly those admitting the diffusion
frame formulation. No choice of a frame or regularity of a matrix square
root is required in the coordinate equation.
-/

noncomputable section
open MeasureTheory Real Set InnerProductSpace
open scoped InnerProductSpace ContDiff

namespace FengWangKac
open Bernstein Higher

/-- The contraction of the convolved matrix of f with the Hessian of g. -/
def landauContraction (f g : Velocity → ℝ) (v : Velocity) :=
  ∑ i, ∑ j, landauBilinear f v (basis i) (basis j) * D (basis i) (D (basis j) g) v

variable {f g : Velocity → ℝ} {v : Velocity} {S : DiffusionFrame}

theorem HasLandauCoefficient.contraction_eq (h : HasLandauCoefficient f v)
    (hg : ContDiff ℝ (1+1) g) (hS : ∀ p, frameQuadratic S p = landauQuadratic f v p) :
    landauContraction f g v = frameLaplacian S g v := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hd : Differentiable ℝ (gradient g) :=
    (toDual ℝ Velocity).symm.differentiable.comp
      ((hg.fderiv_right (m := 1) (by simp)).differentiable le_rfl)
  have he (i : Fin 3) : e i = basis i := EuclideanSpace.basisFun_apply _ _ _
  have hgrad (p q : Velocity) : ⟪fderiv ℝ (gradient g) v p,q⟫_ℝ = D p (D q g) v := by
    simpa only [gradient_inner] using (D_inner_const (hd v) p q).symm
  rw [landauContraction,frameLaplacian_hessian_of_twice hg,frame_hessian_expand e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [frame_expand e]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hgrad, frameBilinear_comm, frame_polarize, hS, hS, hS,
    ← h.polarization, he, he, mul_comm]

/-- A classical solution in the coordinate formulation of Section 1.1. -/
structure IsLandauSolution (u : ℝ → Velocity → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ t → ∀ v, 0 ≤ u t v
  continuous : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ)
  space : ∀ t, 0 < t → ContDiff ℝ (1+1) (u t)
  time : ∀ t, 0 < t → ∀ v, DifferentiableAt ℝ (fun s => u s v) t
  coefficient : ∀ t, 0 < t → ∀ v, HasLandauCoefficient (u t) v
  equation : ∀ t, 0 < t → ∀ v,
    deriv (fun s => u s v) t = landauContraction (u t) (u t) v + 8 * π * u t v ^ 2

variable {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}

theorem IsClassicalLandauSolution.nondivergence (h : IsClassicalLandauSolution u σ) :
    IsLandauSolution u := by
  refine ⟨h.nonneg,h.continuous,h.space,h.time,h.coeff_integrable,?_⟩
  intro t ht v
  have hc : HasLandauCoefficient (u t) v := h.coeff_integrable _ ht v
  rw [hc.contraction_eq (h.space _ ht) (h.factor _ ht v),h.equation _ ht v]

/-- Choose the frame separately at each positive time and observation point.
Its values at nonpositive times do not enter the equation. -/
theorem IsLandauSolution.exists_frame (h : IsLandauSolution u) :
    ∃ σ, IsClassicalLandauSolution u σ := by
  have hs (t : ℝ) (v : Velocity) : ∃ S : DiffusionFrame, 0 < t →
      ∀ p, frameQuadratic S p = landauQuadratic (u t) v p := by
    by_cases ht : 0 < t
    · obtain ⟨S,hS⟩ := exists_landau_frame (ae_of_all _ (h.nonneg t ht.le))
        (h.coefficient t ht v)
      exact ⟨S,fun _ => hS⟩
    exact ⟨0,fun he => (ht he).elim⟩
  choose σ hσ using hs
  refine ⟨σ,h.nonneg,h.continuous,h.space,h.time,h.coefficient,fun t ht v => hσ t v ht,?_⟩
  intro t ht v
  rw [h.equation _ ht v,(h.coefficient t ht v).contraction_eq (h.space t ht) (hσ t v ht)]

theorem landau_nondivergence_iff (u : ℝ → Velocity → ℝ) :
    IsLandauSolution u ↔ ∃ σ, IsClassicalLandauSolution u σ :=
  ⟨IsLandauSolution.exists_frame,fun ⟨_,h⟩ => h.nondivergence⟩

end FengWangKac
