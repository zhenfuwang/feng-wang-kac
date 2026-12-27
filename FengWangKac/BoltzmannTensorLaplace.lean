import FengWangKac.BoltzmannJointLaplace
import FengWangKac.SharpSmoothProductLaw

/-! # Tensorizing exponential tests and passing between densities and laws -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p q : Pair} {σ τ : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure (Configuration n)} {I : Finset (Fin n)}
open Sums Sharp.Rosenthal Finset

theorem LaplaceBound.tensor [IsProbabilityMeasure μ] (h : LaplaceBound μ B) (n : ℕ) :
    JointTransform (law μ n) 1 B := by
  intro Ξ
  change Expected _ (fun V : Configuration n => exp (∑ i, ⟪V i,Ξ i⟫_ℝ))
    (1 * exp (B*(∑ i, ‖Ξ i‖^2)/2))
  simp only [one_mul,mul_sum,sum_div,exp_sum]
  refine ⟨Integrable.fintype_prod (μ := fun _ => μ) (f := fun i v => exp ⟪v,Ξ i⟫_ℝ)
    (fun i => (h (Ξ i)).integrable),?_⟩
  rw [partial_product univ (fun i v => exp ⟪v,Ξ i⟫_ℝ)]
  exact prod_le_prod (fun _ _ => integral_nonneg fun _ => (exp_pos _).le)
    (fun i _ => (h (Ξ i)).le)

theorem transform_iff (hi : Integrable F) (hp : 0 ≤ᵐ[volume] F) :
    JointTransform (ParticleFisher.law F) C B ↔
      (∀ Ξ, Integrable (fun V => F V * laplaceTest Ξ V)) ∧ JointLaplace F C B := by
  have he (Ξ : Configuration n) :
      (∫ V, laplaceTest Ξ V ∂ParticleFisher.law F) = laplaceMean F Ξ := by
    rw [ParticleFisher.integral_law hi hp]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  constructor
  · intro h
    exact ⟨fun Ξ => ParticleFisher.integrable_law hi hp (h Ξ).integrable,
      fun Ξ => (he Ξ).symm.trans_le (h Ξ).le⟩
  rintro ⟨h,h'⟩ Ξ
  refine ⟨?_,(he Ξ).trans_le (h' Ξ)⟩
  rw [ParticleFisher.law,integrable_withDensity_iff_integrable_smul₀'
    hi.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine (h Ξ).congr ?_
  filter_upwards [hp] with V hv
  rw [ENNReal.toReal_ofReal hv,smul_eq_mul]

theorem tensor_laplace (hp : PositiveDensity f) (h : LaplaceBound (hp.law : Measure Velocity) B)
    (n : ℕ) : JointTransform (ParticleFisher.law (tensorDensity (N := n) f)) 1 B := by
  rw [hp.tensor_law]
  exact h.tensor n

theorem SectorLaw.transform (hx : SectorLaw S x) (hs : Sector S R) (h : JointLaplace x C B) :
    JointTransform (ParticleFisher.law x) C B :=
  (transform_iff hx.integrable hx.nonneg).2 ⟨hx.laplace_integrable hs,h⟩

end FengWangKac.Boltzmann
