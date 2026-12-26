import FengWangKac.Macroscopic
import FengWangKac.BarrierLandau
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Uniform anisotropic lower bound for the convolved Coulomb matrix

An integrable upper envelope prevents concentration of unit mass near
any affine line. Compactness of the sphere of pairs (p,q) makes this
uniform in the coefficients of the affine map w ↦ q - w × p.
-/

noncomputable section
open MeasureTheory Filter Set Metric Real
open scoped Topology InnerProductSpace

namespace FengWangKac

private theorem cross_kernel_ne_top {p : Velocity} (hp : p ≠ 0) :
    LinearMap.ker (cross.flip p) ≠ ⊤ := by
  intro h
  have he (i : Fin 3) : cross (EuclideanSpace.single i 1) p = 0 :=
    LinearMap.mem_ker.mp (show EuclideanSpace.single i 1 ∈ LinearMap.ker (cross.flip p) by rw [h]; exact Submodule.mem_top)
  have hi (i : Fin 3) : ‖p‖ ^ 2 = (p i) ^ 2 := by
    have hf := cross_norm_sq (EuclideanSpace.single i 1) p
    rw [he, norm_zero, EuclideanSpace.norm_single, norm_one, EuclideanSpace.inner_single_left] at hf
    simp only [one_pow, one_mul, map_one, zero_pow (by decide : 2 ≠ 0)] at hf
    linarith
  have hn := EuclideanSpace.norm_sq_eq p
  simp only [Real.norm_eq_abs, sq_abs, ← hi, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hn
  norm_num at hn
  nlinarith [norm_pos_iff.mpr hp]

private theorem cross_affine_ne_ae (x : Velocity × Velocity) (hx : x ≠ 0) :
    ∀ᵐ w ∂volume, x.2 - cross w x.1 ≠ 0 := by
  by_cases he : ∃ w, x.2 = cross w x.1
  · obtain ⟨v,hv⟩ := he
    have hp : x.1 ≠ 0 := by
      intro h
      exact hx (Prod.ext h (by simp [hv, h]))
    have hk := Measure.addHaar_submodule volume _ (cross_kernel_ne_top hp)
    have hnull := (measure_preimage_add_right volume (-v) _).trans hk
    have hout : ∀ᵐ w ∂volume, w + -v ∉ LinearMap.ker (cross.flip x.1) := by
      rw [ae_iff]
      simp only [not_not]
      exact hnull
    filter_upwards [hout] with w hw
    intro hz
    apply hw
    change cross (w + -v) x.1 = 0
    rw [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, ← sub_eq_add_neg,
      ← hv, sub_eq_zero, (sub_eq_zero.mp hz).symm]
  · exact ae_of_all _ fun w hw => he ⟨w, sub_eq_zero.mp hw⟩

private def residualWeight (x : Velocity × Velocity) (w : Velocity) :=
  weight w * ‖x.2 - cross w x.1‖ ^ 2

private def tube (g : Velocity → ℝ) (n : ℕ) (x : Velocity × Velocity) (w : Velocity) :=
  max (1 - n * residualWeight x w) 0 * g w

variable {g : Velocity → ℝ}

private theorem tube_bound (hg : ∀ w, 0 ≤ g w) (n : ℕ) (x : Velocity × Velocity)
    (w : Velocity) : ‖tube g n x w‖ ≤ g w := by
  have hn : 0 ≤ residualWeight x w := mul_nonneg (weight_pos w).le (sq_nonneg _)
  rw [tube, Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (hg w))]
  exact mul_le_of_le_one_left (hg w) (max_le (sub_le_self _ (by positivity)) zero_le_one)

private theorem tube_meas (hg : Integrable g) (n : ℕ) (x : Velocity × Velocity) :
    AEStronglyMeasurable (tube g n x) volume := by
  have hc : Continuous (fun w => cross w x.1) :=
    (cross.flip x.1).continuous_of_finiteDimensional
  exact ((continuous_const.sub (continuous_const.mul
    (continuous_weight.mul ((continuous_const.sub hc).norm.pow 2)))).max
    continuous_const).aestronglyMeasurable.mul hg.aestronglyMeasurable

private theorem tube_small (hg : Integrable g) (hn : ∀ w, 0 ≤ g w) :
    ∃ n : ℕ, 0 < n ∧ ∀ x : Velocity × Velocity, ‖x‖ = 1 → (∫ w, tube g n x w) < 1 / 2 := by
  let U (n : ℕ) := {x : Velocity × Velocity | (∫ w, tube g n x w) < 1 / 2}
  have ho (n : ℕ) : IsOpen (U n) := by
    refine isOpen_lt (continuous_of_dominated (tube_meas hg n)
      (fun x => ae_of_all _ (tube_bound hn n x)) hg ?_) continuous_const
    filter_upwards with w
    have hc : Continuous (fun x : Velocity × Velocity => cross w x.1) :=
      (cross w).continuous_of_finiteDimensional.comp continuous_fst
    exact ((continuous_const.sub (continuous_const.mul (continuous_const.mul
      ((continuous_snd.sub hc).norm.pow 2)))).max continuous_const).mul continuous_const
  have hc : sphere (0 : Velocity × Velocity) 1 ⊆ ⋃ n, U n := by
    intro x hx
    rw [mem_sphere, dist_zero_right] at hx
    have ht : Tendsto (fun n => ∫ w, tube g n x w) atTop (𝓝 (∫ _ : Velocity, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence g (fun n => tube_meas hg n x) hg
        (fun n => ae_of_all _ (tube_bound hn n x)) ?_
      filter_upwards [cross_affine_ne_ae x (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))]
        with w hw
      have hw' : 0 < residualWeight x w :=
        mul_pos (weight_pos w) (pow_pos (norm_pos_iff.mpr hw) _)
      apply tendsto_const_nhds.congr'
      filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hw').eventually
        (eventually_ge_atTop 1)] with n h
      simp [tube, max_eq_right (sub_nonpos.mpr h)]
    rw [integral_zero] at ht
    obtain ⟨n, h⟩ := (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
    exact mem_iUnion.mpr ⟨n,h⟩
  have hm : Monotone U := by
    intro n m h x hx
    have hi (k : ℕ) := hg.mono' (tube_meas hg k x) (ae_of_all _ (tube_bound hn k x))
    refine lt_of_le_of_lt (integral_mono (hi m) (hi n) ?_) hx
    intro w
    exact mul_le_mul_of_nonneg_right (max_le_max (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h)
        (mul_nonneg (weight_pos w).le (sq_nonneg _))) _) le_rfl) (hn w)
  obtain ⟨n,hs⟩ := (isCompact_sphere _ _).elim_directed_cover U ho hc hm.directed_le
  exact ⟨n+1, Nat.succ_pos _, fun x hx => hm (Nat.le_succ n)
    (hs (by rw [mem_sphere, dist_zero_right]; exact hx))⟩


private theorem tube_mass_pointwise {f : Velocity → ℝ} (n : ℕ) (v p w : Velocity)
    (hf : 0 ≤ f w) (hu : f w ≤ g w) (y : Velocity × Velocity)
    (hy : ‖(p, cross v p)‖ • y = (p, cross v p)) :
    weight v * ‖(p, cross v p)‖ ^ 2 * f w ≤
      weight v * ‖(p, cross v p)‖ ^ 2 * tube g n y w +
      n * (⟪p, coulomb (v - w) p⟫_ℝ * f w) := by
  let a := ‖(p, cross v p)‖
  have ht : (1 - n * residualWeight y w) * f w ≤ tube g n y w :=
    mul_le_mul (le_max_left _ _) hu hf (le_max_right _ _)
  have he : cross (v - w) p = a • (y.2 - cross w y.1) := by
    have h1 : a • y.1 = p := congrArg Prod.fst hy
    have h2 : a • y.2 = cross v p := congrArg Prod.snd hy
    rw [smul_sub, h2, ← map_smul, h1, map_sub, LinearMap.sub_apply]
  have hq := weighted_cross_le_coulomb v w p
  rw [he, norm_smul, Real.norm_of_nonneg (show 0 ≤ a from norm_nonneg _), mul_pow] at hq
  have h₁ := mul_le_mul_of_nonneg_left ht (mul_nonneg (weight_pos v).le (sq_nonneg a))
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq hf) (Nat.cast_nonneg n)
  unfold residualWeight at h₁
  unfold a at h₁ h₂
  linarith only [h₁,h₂]

/-- Lemma 2.1(iv) in quadratic form. The numerator is the squared radial
component plus (1 + |v|²) times the squared transverse component. -/
theorem landau_anisotropic_lower (hg : Integrable g) (hn : ∀ w, 0 ≤ g w) :
    ∃ c > (0 : ℝ), ∀ f : Velocity → ℝ, (∀ w, 0 ≤ f w) → (∫ w, f w) = 1 →
      (∀ᵐ w ∂volume, f w ≤ g w) → ∀ v p : Velocity,
      Integrable (fun w => ⟪p, coulomb (v - w) p⟫_ℝ * f w) →
      c * (‖p‖ ^ 2 + ‖cross v p‖ ^ 2) / bracket v ^ 3 ≤ landauQuadratic f v p := by
  obtain ⟨n, hn', ht⟩ := tube_small hg hn
  refine ⟨1 / (4 * n), by positivity, ?_⟩
  intro f hf hm hu v p hi
  let x := (p, cross v p)
  by_cases hx : x = 0
  · have hp : p = 0 := congrArg Prod.fst hx
    simp [hp, landauQuadratic]
  let y : Velocity × Velocity := ‖x‖⁻¹ • x
  have hy : ‖x‖ • y = x := smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _
  have hyt := ht y (norm_smul_inv_norm (𝕜 := ℝ) hx)
  let a := weight v * ‖x‖ ^ 2
  have ha : 0 ≤ a := mul_nonneg (weight_pos v).le (sq_nonneg _)
  have hf' := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  have it := hg.mono' (tube_meas hg n y) (ae_of_all _ (tube_bound hn n y))
  have h := integral_mono_ae (hf'.const_mul a) ((it.const_mul a).add (hi.const_mul n))
    (hu.mono fun w hw => tube_mass_pointwise n v p w (hf w) hw y hy)
  simp only [Pi.add_apply] at h
  rw [integral_add (it.const_mul a) (hi.const_mul n), integral_const_mul, integral_const_mul,
    integral_const_mul, hm, mul_one] at h
  have hq : a ≤ 2 * n * landauQuadratic f v p := by
    unfold landauQuadratic
    linarith only [h, mul_le_mul_of_nonneg_left hyt.le ha]
  have hnorm : ‖p‖ ^ 2 + ‖cross v p‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 := by
    rw [two_mul, Prod.norm_def]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2)
  have hfinal := (mul_le_mul_of_nonneg_left hnorm (weight_pos v).le).trans
    (show weight v * (2 * ‖x‖ ^ 2) ≤ 4 * n * landauQuadratic f v p from by
      unfold a at hq
      linarith only [hq])
  rw [div_eq_mul_inv, ← weight, mul_assoc, mul_comm _ (weight v), one_div,
    inv_mul_le_iff₀ (by positivity)]
  exact hfinal

end FengWangKac
