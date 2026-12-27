import FengWangKac.SharpLowerCancellation
import FengWangKac.SharpDualCoulomb

/-! # Strict sign of the initial quadratic source for every non-isotropic Gaussian -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower

variable {n k : ℕ} {F G X Y : Configuration n → ℝ} {a B C D M : ℝ}
open Rosenthal Ghost
variable {r : ℕ} {p l L : ℝ} {f : Velocity → ℝ}
open DualFlux
variable {A : Velocity →L[ℝ] Velocity}
variable {d c : ℝ} {P : ℝ → Configuration n → ℝ} {t T : ℝ} {u : ℝ → Velocity → ℝ}
variable {U H : ℝ}
variable {Y₂ Z₂ : Configuration 2 → ℝ} {K : Velocity × Velocity → ℝ}
  {i j : Fin n} {J : ℝ}
variable {b : InitialBounds} {σ : ℝ → Velocity → DiffusionFrame}
open First
variable {H₁ H₂ : Velocity × Velocity → ℝ}
variable {φ ψ : Velocity → ℝ}
variable {v w : Velocity}
open InnerProductSpace

def angularEnergy (φ : Velocity → ℝ) (z : Velocity × Velocity) :=
  ‖z.1-z.2‖ * ‖testFlux φ z.1 z.2‖^2

theorem Anisotropic.flux (h : Anisotropic A f) : collisionFlux f = testFlux (quad A) := by
  funext v w
  rw [collisionFlux,h.score]
  rfl

theorem Anisotropic.energy_identity (h : Anisotropic A f) (hne : v ≠ w) :
    pairDefect f v w =
      2 * weakKernel (quad A) (v,w) + angularEnergy (quad A) (v,w) := by
  rw [pairDefect_eq,h.flux,h.score]
  have he : ⟪testFlux (quad A) v w, gradient (quad A) v - gradient (quad A) w⟫_ℝ =
      angularEnergy (quad A) (v,w) := by
    rw [real_inner_comm]
    exact coulomb_energy _ _
  rw [he]
  simp only [weakKernel,hne,if_false,Prod.swap_prod_mk,directed]
  ring

theorem Anisotropic.strict (h : Anisotropic A f) (hc : Continuous f)
    (hi : Integrable (joint f (angularEnergy (quad A)))) :
    0 < ∫ z, joint f (angularEnergy (quad A)) z := by
  have hp (z) : 0 ≤ joint f (angularEnergy (quad A)) z :=
    mul_nonneg (mul_nonneg (h.positive _).le (h.positive _).le)
      (mul_nonneg (norm_nonneg _) (sq_nonneg _))
  obtain ⟨v,hv,ht⟩ := h.symm.active h.nonScalar
  have hn : 0 < joint f (angularEnergy (quad A)) (v,0) :=
    mul_pos (mul_pos (h.positive _) (h.positive _))
      (mul_pos (norm_sub_pos_iff.mpr hv) (pow_pos (norm_pos_iff.mpr ht) _))
  have hd : ContinuousAt (joint f (angularEnergy (quad A))) (v,0) :=
    (((hc.comp continuous_fst).mul (hc.comp continuous_snd)).continuousAt).mul
      ((continuous_fst.sub continuous_snd).norm.continuousAt.mul
        ((testFlux_regular (quad_smooth A) hv).continuousAt.norm.pow 2))
  apply (integral_pos_iff_support_of_nonneg hp hi).mpr
  apply Measure.measure_pos_of_mem_nhds volume (x := (v,0))
  filter_upwards [hd.eventually (lt_mem_nhds hn)] with z hz
  exact ne_of_gt hz

theorem Anisotropic.pairMean_neg (h : Anisotropic A f) (hl : 0 < l) (hL : 0 < L)
    (hf : GaussianProfile l L f) (hi : InitialDensity b f) :
    pairMean f (weakKernel (quad A)) < 0 := by
  obtain ⟨hj,hj'⟩ := pair_cancel hl hL hf hi
  obtain ⟨_,_,hk⟩ := h.symm.admissible.kernel
  have ht := joint_integrable hl hL hf hi.continuous hk.test
  have he : joint f (angularEnergy (quad A)) =ᵐ[volume]
      fun z => joint f (Function.uncurry (pairDefect f)) z - 2 * joint f (weakKernel (quad A)) z := by
    have hn : ∀ᵐ z : Velocity × Velocity ∂volume, z.1 ≠ z.2 :=
      (volume_preserving_finTwoArrow Velocity).symm.quasiMeasurePreserving.ae
        (ae_velocities_ne (by decide : (0 : Fin 2) ≠ 1))
    filter_upwards [hn] with z hz
    rcases z with ⟨v,w⟩
    simp only [joint,Function.uncurry,h.energy_identity (show v ≠ w from hz)]
    ring
  have hu := h.strict hi.continuous ((hj.sub' (ht.const_mul 2)).congr he.symm)
  rw [integral_congr_ae he,integral_sub hj (ht.const_mul _),integral_const_mul,hj'] at hu
  rw [pairMean_eq]
  linarith only [hu]

end FengWangKac.Sharp.Lower
