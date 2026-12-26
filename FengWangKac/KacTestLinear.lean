import FengWangKac.GeneratorIntegral
import FengWangKac.LandauBilinear

/-!
# Linearity of the master generator on smooth tests

The generator is a differential expression with coefficients singular
on particle diagonals. We verify linearity off those diagonals before
taking its equivalence class in a weighted space.
-/

noncomputable section
open MeasureTheory Finset
open scoped ContDiff

namespace FengWangKac.KacTest

variable {N : ℕ} {V : Configuration N} {φ ψ : Configuration N → ℝ}

def space (N : ℕ) : Submodule ℝ (Configuration N → ℝ) where
  carrier := {φ | ContDiff ℝ ∞ φ ∧ HasCompactSupport φ}
  zero_mem' := ⟨contDiff_const,by simp [HasCompactSupport,tsupport,Function.support]⟩
  add_mem' := fun hx hy => ⟨hx.1.add hy.1,hx.2.add hy.2⟩
  smul_mem' := fun c _ hx => ⟨contDiff_const.smul hx.1,
    hx.2.comp_left (g := fun x => c • x) (smul_zero _)⟩

theorem smooth (x : space N) : ContDiff ℝ ∞ x.val := x.property.1
theorem compact (x : space N) : HasCompactSupport x.val := x.property.2

private theorem gradient_linear (h : DifferentiableAt ℝ φ V) (g : DifferentiableAt ℝ ψ V)
    (a : ℝ) (i : Fin N) :
    particleGradient (a • φ + ψ) i V = a • particleGradient φ i V + particleGradient ψ i V := by
  rw [particleGradient_eq ((h.const_smul a).add g),particleGradient_eq h,particleGradient_eq g,
    fderiv_add (h.const_smul a) g, fderiv_const_smul h, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.smul_comp, map_add, map_smul]

private theorem flux_linear (h : Differentiable ℝ φ) (g : Differentiable ℝ ψ)
    (a : ℝ) (i j : Fin N) :
    kacPairFlux (a • φ + ψ) i j = a • kacPairFlux φ i j + kacPairFlux ψ i j := by
  funext W
  obtain ⟨T,hT⟩ := coulomb_linearMap_apply (W i - W j)
  simp only [Pi.add_apply,Pi.smul_apply,kacPairFlux,gradient_linear (h W) (g W),
    ← hT,map_sub,map_add,map_smul]
  module

private theorem divergence_linear {X Y : Configuration N → Velocity}
    (h : DifferentiableAt ℝ X V) (g : DifferentiableAt ℝ Y V) (a : ℝ) (i : Fin N) :
    particleDivergence (a • X + Y) i V =
      a * particleDivergence X i V + particleDivergence Y i V := by
  simp only [particleDivergence,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have hd {Z : Configuration N → Velocity} (hZ : DifferentiableAt ℝ Z V) :
      DifferentiableAt ℝ (fun W => Z W k) V :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp V hZ
  exact congrArg (fun p : Velocity => p k) (gradient_linear (hd h) (hd g) a i)

theorem generator_linear (h : ContDiff ℝ ∞ φ) (g : ContDiff ℝ ∞ ψ) (a : ℝ) :
    kacGenerator (a • φ + ψ) =ᵐ[volume] a • kacGenerator φ + kacGenerator ψ := by
  have hfree : ∀ᵐ W : Configuration N ∂volume, ∀ i j : Fin N, i < j → W i ≠ W j := by
    simp only [ae_all_iff]
    exact fun _ _ hij => ae_velocities_ne hij.ne
  filter_upwards [hfree] with W hw
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,kacGenerator,← mul_div_assoc,
    ← add_div,mul_sum,← sum_add_distrib]
  refine congrArg (fun x : ℝ => x / N) (sum_congr rfl fun i _ =>
    sum_congr rfl fun j hj => ?_)
  have hd := differentiableAt_kacPairFlux h (hw i j (mem_Ioi.mp hj))
  have he := differentiableAt_kacPairFlux g (hw i j (mem_Ioi.mp hj))
  rw [flux_linear (h.differentiable (by simp)) (g.differentiable (by simp)),
    divergence_linear hd he,divergence_linear hd he]
  ring

end FengWangKac.KacTest
