import FengWangKac.SharpSmoothCalculus
import FengWangKac.OrderedLogProduct

/-!
# Higher derivatives on the compact smoothing kernel

The bump is differentiated in fixed coordinates. All scale dependence
is an explicit power, and every positive-order kernel has zero mass.
-/

noncomputable section
open MeasureTheory Real ContinuousLinearMap
open scoped ContDiff Convolution
namespace FengWangKac.Sharp.Common
open Higher HigherBernstein Bernstein

variable {K g : Velocity → ℝ} {h : ℝ}

def average (K : Velocity → ℝ) (h : ℝ) (g : Velocity → ℝ) (v : Velocity) :=
  ∫ y, K y * g (v - h • y)

theorem average_int (hk : Continuous K) (hc : HasCompactSupport K) (hg : Continuous g)
    (h : ℝ) (v : Velocity) : Integrable (fun y => K y * g (v - h • y)) :=
  (hk.mul (hg.comp (continuous_const.sub (continuous_const.smul continuous_id)))).integrable_of_hasCompactSupport
    hc.mul_right

theorem average_derivative (hk : ContDiff ℝ ∞ K) (hc : HasCompactSupport K)
    (hg : Continuous g) (hh : 0 < h) (v : Velocity) (i : Fin 3) :
    D (basis i) (average K h g) v = h⁻¹ * average (D (basis i) K) h g v := by
  let G := fun y => g (h • y)
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (lsmul ℝ ℝ).flip
  have he : average K h g = (K ⋆[lsmul ℝ ℝ, volume] G) ∘ (fun v => h⁻¹ • v) := by
    funext x
    rw [Function.comp_apply,convolution_lsmul]
    simp only [G,smul_sub,smul_inv_smul₀ hh.ne',average,smul_eq_mul]
  have hk' : ContDiff ℝ 1 K := hk.of_le (by simp)
  have hi : LocallyIntegrable G volume :=
    (show Continuous G from hg.comp (continuous_const.smul continuous_id)).locallyIntegrable
  have hd := hc.hasFDerivAt_convolution_right B (show LocallyIntegrable G volume from hi)
    hk' (h⁻¹ • v)
  have hx := hd.comp v ((hasFDerivAt_id (𝕜 := ℝ) v).const_smul (h⁻¹))
  rw [D,he,← convolution_flip]
  change fderiv ℝ ((G ⋆[B, volume] K) ∘ (fun x => h⁻¹ • x)) v (basis i) = _
  rw [hx.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,convolution_precompR_apply B (show LocallyIntegrable G volume from hi)
      (hc.fderiv ℝ) (hk'.continuous_fderiv le_rfl),convolution_eq_swap]
  simp only [B,G,smul_sub,smul_inv_smul₀ hh.ne',flip_apply,lsmul_apply,map_smul,smul_eq_mul,
    average,D,mul_assoc,integral_const_mul]

theorem kernel_compact_partial (I : Word) : HasCompactSupport (partialD I kernel) := by
  induction I with
  | nil => exact kernel_compact
  | cons i I ih => exact ih.fderiv_apply ℝ (basis i)

theorem kernel_support_partial (I : Word) (y : Velocity) (hy : partialD I kernel y ≠ 0) :
    ‖y‖ ≤ 1 := by
  apply kernel_support
  by_contra he
  have h : y ∉ tsupport (partialD I kernel) := by
    clear hy
    induction I with
    | nil => exact he
    | cons i I ih =>
      intro hu
      apply ih
      apply tsupport_fderiv_subset (𝕜 := ℝ)
      apply closure_mono _ hu
      exact fun x hx hx' => hx (by rw [cons,D,show fderiv ℝ (partialD I kernel) x = 0 from hx']; rfl)
  exact h (subset_tsupport _ hy)

theorem smooth_partial (hg : Continuous g) (hh : 0 < h) (I : Word) :
    partialD I (Sharp.smooth h g) =
      fun v => h⁻¹ ^ I.length * average (partialD I kernel) h g v := by
  induction I with
  | nil => funext v; simp [average,Sharp.smooth,smul_eq_mul]
  | cons i I ih =>
    funext v
    rw [cons,ih,D]
    change fderiv ℝ (h⁻¹ ^ I.length • average (partialD I kernel) h g) v (basis i) = _
    rw [fderiv_const_smul_of_field,Pi.smul_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    change h⁻¹ ^ I.length * D (basis i) (average (partialD I kernel) h g) v = _
    rw [average_derivative (HigherBernstein.smooth kernel_smooth I)
      (kernel_compact_partial I) hg hh]
    rw [List.length_cons,pow_succ,cons,mul_assoc]

end FengWangKac.Sharp.Common
