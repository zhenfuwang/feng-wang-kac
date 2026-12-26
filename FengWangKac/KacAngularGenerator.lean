import FengWangKac.KacAngularDivergence
import FengWangKac.CoulombDivergence

/-!
# The Kac generator as a sum of angular squares

The three angular directions resolve the numerator of the Coulomb
projection. Its scalar inverse-cube factor has radial derivative and so
does not contribute to the divergence. The resulting second derivatives
are classical at every configuration with distinct velocities.
-/

noncomputable section
open MeasureTheory Finset
open scoped ContDiff InnerProductSpace

namespace FengWangKac

variable {N : ℕ} {φ : Configuration N → ℝ} {V : Configuration N} {i j : Fin N}

namespace KacAngular

theorem resolve (z p : Velocity) :
    ‖z‖ ^ 2 • p - ⟪z,p⟫_ℝ • z =
      ∑ k : Fin 3, cross z p k • cross (axis k) z := by
  apply ext_inner_left ℝ
  intro q
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,inner_sum]
  simp only [real_inner_smul_right,coordinate]
  have hd : (∑ k : Fin 3, cross z p k * cross z q k) = ⟪cross z q,cross z p⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    rfl
  rw [hd,cross_inner,real_inner_self_eq_norm_sq]

private theorem div_sum (X : Fin 3 → Configuration N → Velocity)
    (hX : ∀ k, ContDiff ℝ ∞ (X k)) (i : Fin N) (V : Configuration N) :
    particleDivergence (fun W => ∑ k, X k W) i V =
      ∑ k, particleDivergence (X k) i V := by
  have hs (W : Configuration N) (m : Fin 3) : (∑ k, X k W) m = ∑ k, X k W m :=
    map_sum (EuclideanSpace.proj (𝕜 := ℝ) m) (fun k => X k W) Finset.univ
  have hd (m k : Fin 3) : DifferentiableAt ℝ (fun W => X k W m) V :=
    (EuclideanSpace.proj (𝕜 := ℝ) m).differentiableAt.comp V
      ((hX k).differentiable (by simp) V)
  unfold particleDivergence
  rw [sum_comm (f := fun k m => particleGradient (fun W => X k W m) i V m)]
  refine sum_congr rfl fun m _ => ?_
  simp_rw [hs]
  have hu : DifferentiableAt ℝ (fun W => ∑ k, X k W m) V :=
    DifferentiableAt.fun_sum (A := fun k W => X k W m) fun k _ => hd m k
  rw [particleGradient_apply hu,fderiv_fun_sum (fun k _ => hd m k),ContinuousLinearMap.sum_apply]
  exact sum_congr rfl fun k _ => (particleGradient_apply (hd m k) i m).symm

theorem numerator_div (hφ : ContDiff ℝ ∞ φ) (i j : Fin N) (V : Configuration N) :
    let P := particleGradient φ i - particleGradient φ j
    particleDivergence (fluxNumerator P i j) i V -
      particleDivergence (fluxNumerator P i j) j V =
      ∑ k : Fin 3, angular (angular φ i j k) i j k V := by
  let P := particleGradient φ i - particleGradient φ j
  let X := fun k (W : Configuration N) => angular φ i j k W • field i j k W
  have hX (k : Fin 3) : ContDiff ℝ ∞ (X k) :=
    (contDiff_angular hφ i j k).smul (field i j k).contDiff
  have he : fluxNumerator P i j = fun W => ∑ k, X k W :=
    funext fun W => resolve (W i - W j) (P W)
  dsimp only
  rw [he,div_sum X hX,div_sum X hX,← sum_sub_distrib]
  exact sum_congr rfl fun k _ =>
    angular_divergence ((contDiff_angular hφ i j k).differentiable (by simp) V) i j k

theorem pair (hφ : ContDiff ℝ ∞ φ) (hv : V i ≠ V j) :
    particleDivergence (kacPairFlux φ i j) i V -
      particleDivergence (kacPairFlux φ i j) j V =
      ‖V i - V j‖⁻¹ ^ 3 * ∑ k : Fin 3, angular (angular φ i j k) i j k V := by
  have hij : i ≠ j := fun h => hv (congrArg V h)
  let P := particleGradient φ i - particleGradient φ j
  let X := fluxNumerator P i j
  have he : kacPairFlux φ i j = fun W => regularWeight 0 (separationSq i j W) • X W := by
    funext W
    rw [regularWeight_zero]
    exact coulomb_eq_inv_cube_smul P i j W
  have hd : DifferentiableAt ℝ X V :=
    (contDiff_fluxNumerator
      ((contDiff_particleGradient hφ i).sub (contDiff_particleGradient hφ j)) i j).differentiable
        (by simp) V
  have hp : 0 < separationSq i j V + 0 := by
    rw [add_zero]
    exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hv)) 2
  have hs : separationSq j i = separationSq i j := funext fun W => by
    simp only [separationSq,norm_sub_rev (W i) (W j)]
  have ho : ⟪V j - V i,X V⟫_ℝ = 0 := by
    rw [← neg_sub,inner_neg_left,fluxNumerator_orthogonal,neg_zero]
  have hj := particleDivergence_separation hij.symm
    (regularWeight_diff (by rw [hs]; exact hp : 0 < separationSq j i V + 0)) hd ho
  rw [hs] at hj
  rw [he,particleDivergence_separation hij (regularWeight_diff hp) hd
    (fluxNumerator_orthogonal P i j V),hj,← mul_sub,regularWeight_zero,inv_pow]
  exact congrArg _ (numerator_div hφ i j V)

end KacAngular

theorem kacGenerator_eq_angular (hφ : ContDiff ℝ ∞ φ) (hv : Function.Injective V) :
    kacGenerator φ V =
      (∑ i, ∑ j ∈ Ioi i, ‖V i - V j‖⁻¹ ^ 3 *
        ∑ k : Fin 3, angular (angular φ i j k) i j k V) / N := by
  refine congrArg (fun x : ℝ => x / (N : ℝ)) (sum_congr rfl fun i _ =>
    sum_congr rfl fun j hj => ?_)
  exact KacAngular.pair hφ (hv.ne (mem_Ioi.mp hj).ne)

end FengWangKac
