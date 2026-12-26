import FengWangKac.Conservation
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Module

/-!
# Commutation of the Kac generator with energy multipliers

For Section 3.1, differentiating a multiplier produces a radial vector at
each of two stages. Its flux is zero and its contraction against the flux
of the test function is zero. The second product rule only needs to hold
away from collisions, a set of full configuration volume.
-/

noncomputable section

open MeasureTheory Finset InnerProductSpace
open scoped ContDiff

namespace FengWangKac

variable {N : ℕ} {V : Configuration N} {φ χ : Configuration N → ℝ}
variable {ψ : ℝ → ℝ} {X : Configuration N → Velocity}

private def injectionAt (i : Fin N) : Velocity →L[ℝ] Configuration N :=
  ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ Velocity))

/-- A particle gradient is the Riesz representative of the full derivative
restricted to increments in the selected particle variable. -/
private theorem particleGradient_eq (hφ : DifferentiableAt ℝ φ V) (i : Fin N) :
    particleGradient φ i V =
      (toDual ℝ Velocity).symm ((fderiv ℝ φ V).comp (injectionAt i)) := by
  have hu : HasFDerivAt (Function.update V i) (injectionAt i) (V i) :=
    hasFDerivAt_update V (V i)
  have hw : DifferentiableAt ℝ φ (Function.update V i (V i)) := by
    rwa [Function.update_eq_self]
  have hd := (hw.hasFDerivAt.comp (V i) hu).fderiv
  rw [Function.update_eq_self] at hd
  exact congrArg (toDual ℝ Velocity).symm hd

theorem differentiable_particleGradient (hφ : ContDiff ℝ ∞ φ) (i : Fin N) :
    Differentiable ℝ (particleGradient φ i) := by
  have hd : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  rw [show particleGradient φ i = fun V =>
    (toDual ℝ Velocity).symm ((fderiv ℝ φ V).comp (injectionAt i)) from
      funext fun V => particleGradient_eq (hφ.differentiable (by simp) V) i]
  exact (toDual ℝ Velocity).symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiable.comp
    (hd.clm_comp (differentiable_const (injectionAt i)))

theorem particleGradient_mul (hχ : DifferentiableAt ℝ χ V) (hφ : DifferentiableAt ℝ φ V)
    (i : Fin N) :
    particleGradient (χ * φ) i V =
      χ V • particleGradient φ i V + φ V • particleGradient χ i V := by
  rw [particleGradient_eq (hχ.mul hφ), particleGradient_eq hφ, particleGradient_eq hχ,
    fderiv_mul hχ hφ, ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.smul_comp, map_add, map_smulₛₗ, map_smulₛₗ]
  rfl

/-- A divergence product rule written in the coordinates used by the generator. -/
theorem particleDivergence_smul (hχ : DifferentiableAt ℝ χ V)
    (hX : DifferentiableAt ℝ X V) (i : Fin N) :
    particleDivergence (fun W => χ W • X W) i V =
      χ V * particleDivergence X i V + ⟪particleGradient χ i V, X V⟫_ℝ := by
  simp only [particleDivergence, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  have hk : DifferentiableAt ℝ (fun W => X W k) V :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp V hX
  exact congrArg (fun u : Velocity => u k) (particleGradient_mul hχ hk i)

/-- Regularity of the flux is only used when the two velocities differ. -/
theorem differentiableAt_kacPairFlux (hφ : ContDiff ℝ ∞ φ) {i j : Fin N}
    (hne : V i ≠ V j) : DifferentiableAt ℝ (kacPairFlux φ i j) V := by
  have hz : DifferentiableAt ℝ (fun W : Configuration N => W i - W j) V := by fun_prop
  have hg := (differentiable_particleGradient hφ i V).sub
    (differentiable_particleGradient hφ j V)
  have hz₀ := sub_ne_zero.mpr hne
  have hn := hz.norm ℝ hz₀
  have hn₀ := norm_ne_zero_iff.mpr hz₀
  exact (hn.inv hn₀).smul
    (hg.sub (((hz.inner ℝ hg).mul ((hn.fun_pow 2).inv (pow_ne_zero 2 hn₀))).smul hz))

private theorem coulomb_linear (z p q : Velocity) (a b : ℝ) :
    coulomb z (a • p + b • q) = a • coulomb z p + b • coulomb z q := by
  simp only [coulomb, inner_add_right, real_inner_smul_right, div_eq_mul_inv]
  module

/-- The differentiated multiplier has radial pair gradient, hence zero flux. -/
theorem kacPairFlux_mul_energy (hψ : Differentiable ℝ ψ) (hφ : Differentiable ℝ φ)
    (i j : Fin N) :
    kacPairFlux ((ψ ∘ energy) * φ) i j =
      fun V => ψ (energy V) • kacPairFlux φ i j V := by
  have hχ : Differentiable ℝ (ψ ∘ energy (N := N)) :=
    hψ.comp (contDiff_energy.differentiable (by simp))
  funext V
  have hzero := congrFun (kacPairFlux_comp_energy hψ i j) V
  change coulomb (V i - V j)
    (particleGradient (ψ ∘ energy) i V - particleGradient (ψ ∘ energy) j V) = 0 at hzero
  rw [kacPairFlux, particleGradient_mul (hχ V) (hφ V), particleGradient_mul (hχ V) (hφ V),
    add_sub_add_comm, ← smul_sub, ← smul_sub, coulomb_linear, hzero, smul_zero, add_zero]
  rfl

private theorem kacPairDivergence_mul_energy (hψ : Differentiable ℝ ψ) (hφ : ContDiff ℝ ∞ φ)
    {i j : Fin N} (hne : V i ≠ V j) :
    particleDivergence (kacPairFlux ((ψ ∘ energy) * φ) i j) i V -
      particleDivergence (kacPairFlux ((ψ ∘ energy) * φ) i j) j V =
    ψ (energy V) * (particleDivergence (kacPairFlux φ i j) i V -
      particleDivergence (kacPairFlux φ i j) j V) := by
  have hχ : Differentiable ℝ (ψ ∘ energy (N := N)) :=
    hψ.comp (contDiff_energy.differentiable (by simp))
  have hX := differentiableAt_kacPairFlux hφ hne
  have horth : ⟪V i - V j, kacPairFlux φ i j V⟫_ℝ = 0 := coulomb_orthogonal _ _
  rw [kacPairFlux_mul_energy hψ (hφ.differentiable (by simp))]
  change particleDivergence (fun W => (ψ ∘ energy) W • kacPairFlux φ i j W) i V -
      particleDivergence (fun W => (ψ ∘ energy) W • kacPairFlux φ i j W) j V = _
  rw [particleDivergence_smul (hχ V) hX, particleDivergence_smul (hχ V) hX,
    add_sub_add_comm, ← inner_sub_left, particleGradient_comp_energy hψ,
    particleGradient_comp_energy hψ, ← smul_sub, real_inner_smul_left, horth,
    mul_zero, add_zero, ← mul_sub]
  rfl

/-- Each collision diagonal is a proper linear subspace. -/
theorem ae_velocities_ne {i j : Fin N} (hne : i ≠ j) :
    ∀ᵐ V : Configuration N ∂volume, V i ≠ V j := by
  let P (k : Fin N) : Configuration N →ₗ[ℝ] Velocity :=
    LinearMap.proj (R := ℝ) (φ := fun _ => Velocity) k
  let A := P i - P j
  have hker : LinearMap.ker A ≠ ⊤ := by
    obtain ⟨v, hv⟩ := exists_ne (0 : Velocity)
    intro h
    have hm : Pi.single i v ∈ LinearMap.ker A := by rw [h]; exact Submodule.mem_top
    apply hv
    simpa [LinearMap.mem_ker, A, P, Pi.single_eq_of_ne hne.symm] using hm
  rw [ae_iff]
  convert Measure.addHaar_submodule volume (LinearMap.ker A) hker using 2
  ext V
  simp [LinearMap.mem_ker, A, P, sub_eq_zero]

/-- Almost everywhere, multiplication by any smooth function of energy
commutes with the divergence-form Kac generator. -/
theorem kacGenerator_mul_energy_ae (hψ : Differentiable ℝ ψ) (hφ : ContDiff ℝ ∞ φ) :
    ∀ᵐ V ∂volume, kacGenerator ((ψ ∘ energy) * φ) V =
      ψ (energy V) * kacGenerator φ V := by
  have hfree : ∀ᵐ V : Configuration N ∂volume, ∀ i j : Fin N, i < j → V i ≠ V j := by
    simp only [ae_all_iff]
    intro i j hij
    exact ae_velocities_ne hij.ne
  filter_upwards [hfree] with V hV
  rw [kacGenerator, kacGenerator, ← mul_div_assoc, mul_sum]
  refine congrArg (fun x : ℝ => x / N) (sum_congr rfl fun i _ => ?_)
  rw [mul_sum]
  exact sum_congr rfl fun j hj => kacPairDivergence_mul_energy hψ hφ
    (hV i j (mem_Ioi.mp hj))

end FengWangKac
