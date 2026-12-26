import FengWangKac.KacDiffusion
import FengWangKac.CoulombTraceBilinear

/-!
# Expansion of the divergence-form pair operator

When the two velocities are distinct, differentiating the pair gradient
gives the frozen diffusion term. Differentiating the matrix gives the
drift twice, since opposite displacements at the two particles add in
their relative velocity.
-/

noncomputable section
open Real Finset InnerProductSpace
open scoped ContDiff

namespace FengWangKac.KacDiffusion

variable {N : ℕ} {φ : Configuration N → ℝ} {V : Configuration N} {i j : Fin N}

def increment (i j : Fin N) : Velocity →L[ℝ] Configuration N := injectionAt i - injectionAt j

def separation (i j : Fin N) : Configuration N →L[ℝ] Velocity :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Velocity) i - ContinuousLinearMap.proj j

theorem separation_apply (i j : Fin N) (V : Configuration N) :
    separation i j V = V i - V j := rfl

theorem separation_increment (h : i ≠ j) (p : Velocity) :
    separation i j (increment i j p) = (2:ℝ) • p := by
  rw [separation_apply]
  simp [increment,injectionAt,h,h.symm,two_smul]

def pairGradient (φ : Configuration N → ℝ) (i j : Fin N) :=
  particleGradient φ i - particleGradient φ j

theorem pairGradient_diff (hφ : ContDiff ℝ ∞ φ) (i j : Fin N) :
    Differentiable ℝ (pairGradient φ i j) :=
  (differentiable_particleGradient hφ i).sub (differentiable_particleGradient hφ j)

theorem pairGradient_inner (hφ : DifferentiableAt ℝ φ V) (i j : Fin N) (p : Velocity) :
    ⟪pairGradient φ i j V,p⟫_ℝ = fderiv ℝ φ V (increment i j p) := by
  rw [pairGradient,Pi.sub_apply,inner_sub_left,particleGradient_eq hφ,particleGradient_eq hφ,
    toDual_symm_apply,toDual_symm_apply,increment,ContinuousLinearMap.sub_apply,map_sub]
  rfl

theorem pairHessian_inner (hφ : ContDiff ℝ ∞ φ) (i j : Fin N)
    (V : Configuration N) (p q : Velocity) :
    ⟪fderiv ℝ (pairGradient φ i j) V (increment i j p),q⟫_ℝ =
      fderiv ℝ (fderiv ℝ φ) V (increment i j p) (increment i j q) := by
  have hd := (hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) V
  have he : (fun W => ⟪pairGradient φ i j W,q⟫_ℝ) =
      fun W => fderiv ℝ φ W (increment i j q) :=
    funext fun W => pairGradient_inner (hφ.differentiable (by simp) W) i j q
  have hx := congrArg (fun g : Configuration N → ℝ => fderiv ℝ g V (increment i j p)) he
  dsimp only at hx
  rw [fderiv_inner_apply ℝ (pairGradient_diff hφ i j V) (differentiableAt_const _),
    (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (increment i j q) V)).fderiv] at hx
  simpa using hx

private theorem kernel_diff (p : Velocity) {z : Velocity} (hz : z ≠ 0) :
    DifferentiableAt ℝ (fun x => coulomb x p) z := by
  have h : DifferentiableAt ℝ (fun x : Velocity => x) z := differentiableAt_id
  have hp : DifferentiableAt ℝ (fun _ : Velocity => p) z := differentiableAt_const _
  have hn := h.norm ℝ hz
  have h₀ := norm_ne_zero_iff.mpr hz
  exact (hn.inv h₀).smul (hp.sub (((h.inner ℝ hp).mul ((hn.fun_pow 2).inv (pow_ne_zero 2 h₀))).smul h))

private theorem kernel_pair_derivative (p q : Velocity) (hv : V i ≠ V j) :
    ⟪fderiv ℝ (fun W => coulomb (separation i j W) p) V (increment i j p),q⟫_ℝ =
      2 * fderiv ℝ (fun z => ⟪p,coulomb z q⟫_ℝ) (V i - V j) p := by
  have hij : i ≠ j := ne_of_apply_ne V hv
  have hk := kernel_diff p (show separation i j V ≠ 0 from sub_ne_zero.mpr hv)
  have he : (fun z => ⟪p,coulomb z q⟫_ℝ) = fun z => ⟪coulomb z p,q⟫_ℝ :=
    funext fun z => coulomb_symmetric z p q
  change ⟪fderiv ℝ ((fun z => coulomb z p) ∘ separation i j) V _,_⟫_ℝ =
    2 * fderiv ℝ _ (separation i j V) p
  rw [he,fderiv_inner_apply ℝ hk (differentiableAt_const _),
    (hk.hasFDerivAt.comp V (separation i j).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply,separation_increment hij,map_smul,real_inner_smul_left]
  simp

private theorem flux_derivative (hφ : ContDiff ℝ ∞ φ) (hv : V i ≠ V j) (k : Fin 3) :
    fderiv ℝ (fun W => kacPairFlux φ i j W k) V (increment i j (axis k)) =
      ⟪fderiv ℝ (pairGradient φ i j) V (increment i j (axis k)),
        coulomb (V i - V j) (axis k)⟫_ℝ +
      2 * fderiv ℝ (fun z => ⟪axis k,coulomb z (pairGradient φ i j V)⟫_ℝ)
        (V i - V j) (axis k) := by
  have hk := kernel_diff (axis k) (show separation i j V ≠ 0 from sub_ne_zero.mpr hv)
  have hd : DifferentiableAt ℝ (fun W => coulomb (separation i j W) (axis k)) V :=
    hk.comp V (separation i j).differentiableAt
  have he : (fun W => kacPairFlux φ i j W k) =
      fun W => ⟪coulomb (separation i j W) (axis k),pairGradient φ i j W⟫_ℝ := by
    funext W
    rw [← coulomb_symmetric,real_inner_comm]
    simp [axis,kacPairFlux,pairGradient,separation_apply,EuclideanSpace.inner_single_right]
  rw [he,fderiv_inner_apply ℝ hd (pairGradient_diff hφ i j V),
    kernel_pair_derivative _ _ hv,real_inner_comm (coulomb _ _)]
  rfl

theorem divergence_pair (hφ : ContDiff ℝ ∞ φ) (hv : V i ≠ V j) :
    particleDivergence (kacPairFlux φ i j) i V - particleDivergence (kacPairFlux φ i j) j V =
      2 * fderiv ℝ φ V (increment i j (drift (V i - V j))) +
        ∑ k, fderiv ℝ (fderiv ℝ φ) V (increment i j (sigma (V i - V j) (axis k)))
          (increment i j (sigma (V i - V j) (axis k))) := by
  let H := (fderiv ℝ (pairGradient φ i j) V).comp (increment i j)
  have ht : particleDivergence (kacPairFlux φ i j) i V -
      particleDivergence (kacPairFlux φ i j) j V =
      ∑ k, fderiv ℝ (fun W => kacPairFlux φ i j W k) V (increment i j (axis k)) := by
    rw [particleDivergence,particleDivergence,← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    have hk : DifferentiableAt ℝ (fun W => kacPairFlux φ i j W k) V :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp V (differentiableAt_kacPairFlux hφ hv)
    rw [particleGradient_apply hk,particleGradient_apply hk,
      increment,ContinuousLinearMap.sub_apply,map_sub]
    rfl
  have hf := contraction (V i - V j) H
  simp only [H,ContinuousLinearMap.comp_apply,pairHessian_inner hφ] at hf
  rw [ht,← pairGradient_inner (hφ.differentiable (by simp) V)]
  simp_rw [flux_derivative hφ hv]
  rw [sum_add_distrib,← mul_sum,add_comm]
  congr 1
  · rw [show (∑ k, fderiv ℝ (fun z => ⟪axis k,coulomb z (pairGradient φ i j V)⟫_ℝ)
      (V i - V j) (axis k)) = _ from
      coulomb_kernel_trace (pairGradient φ i j V) (sub_ne_zero.mpr hv)]
    rw [drift,real_inner_smul_right,real_inner_comm,coulombScalar]
    ring
  · simp_rw [pairHessian_inner hφ]
    exact hf.symm

end FengWangKac.KacDiffusion
