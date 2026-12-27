import FengWangKac.SharpCrossMarginal
import FengWangKac.SharpCrossNear
import FengWangKac.SharpFirstExhaust
import FengWangKac.KacDiagonalFatou
import FengWangKac.SpatialProfile

/-! # Recovering the full Fisher information of a smooth positive density -/

noncomputable section
open MeasureTheory Real
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Cross

variable {N r : ℕ} {l L G H p M B D I c Q d : ℝ} {f g s : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ : Velocity → Velocity}
open First Filter
open scoped Topology

def cutCost (s : Velocity → ℝ) (m : ℕ) (v : Velocity) :=
  cutoff m v * (‖logGradient s v‖^2 * s v)

theorem cutCost_nonneg (hp : ∀ v, 0 < s v) (m : ℕ) (v : Velocity) :
    0 ≤ cutCost s m v :=
  mul_nonneg (fluxCutoff_nonneg _ _) (mul_nonneg (sq_nonneg _) (hp v).le)

theorem Fisher.truncated (h : Fisher s I) (hI : 0 ≤ I) (hs : ContDiff ℝ ∞ s)
    (hp : ∀ v, 0 < s v) (hi : Integrable s) (m : ℕ) :
    Integrable (cutCost s m) ∧ (∫ v, cutCost s m v) ≤ I^2 := by
  have hd := contDiff_logGradient hp (hs.of_le
    (WithTop.coe_le_coe.mpr (show (1 + 1 : ℕ∞) ≤ ⊤ from le_top)))
  have hj : Integrable (cutCost s m) := ((cutoff_smooth m).continuous.mul
    ((hd.continuous.norm.pow 2).mul hs.continuous)).integrable_of_hasCompactSupport
      (cutoff_compact m).mul_right
  let X := fun v => cutoff m v • logGradient s v
  have hx : ContDiff ℝ 1 X := ((cutoff_smooth m).of_le (by simp)).smul hd
  have hk : HasCompactSupport X := (cutoff_compact m).smul_right
  have he (v) : ⟪gradient s v,X v⟫_ℝ = cutCost s m v := by
    rw [gradient_eq_density_smul_logGradient (hs.differentiable (by simp)) hp v]
    unfold X cutCost
    rw [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
    ring
  have ht := h X hx hk
  rw [compact_ibp (hs.of_le (by simp)) hx hk,abs_neg] at ht
  simp_rw [he] at ht
  have hb : (∫ v, ‖X v‖^2 * s v) ≤ ∫ v, cutCost s m v := by
    refine integral_mono (sq_int hi hx hk) hj fun v => ?_
    have hm : 0 ≤ cutoff m v := fluxCutoff_nonneg _ _
    unfold X cutCost
    rw [norm_smul,Real.norm_of_nonneg hm,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hm (fluxCutoff_le_one _ _)
      (by decide : 2 ≠ 0)) (mul_nonneg (sq_nonneg _) (hp _).le)
  have hu := (le_abs_self _).trans (ht.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hb) hI))
  have hz := sq_sqrt (integral_nonneg (μ := volume) (cutCost_nonneg hp m))
  exact ⟨hj,by nlinarith only [hu,hz,sq_nonneg (I-√(∫ v, cutCost s m v))]⟩

theorem Fisher.information (h : Fisher s I) (hI : 0 ≤ I) (hs : ContDiff ℝ ∞ s)
    (hp : ∀ v, 0 < s v) (hi : Integrable s) :
    Integrable (fun v => ‖logGradient s v‖^2 * s v) ∧
    (∫ v, ‖logGradient s v‖^2 * s v) ≤ I^2 := by
  have hh := h.truncated hI hs hp hi
  have ht : ∀ᵐ v ∂volume, Tendsto (fun m => cutCost s m v) atTop
      (𝓝 (‖logGradient s v‖^2 * s v)) := by
    filter_upwards with v
    apply tendsto_const_nhds.congr'
    filter_upwards [cutoff_eventually v] with m hm
    rw [cutCost,hm.1,one_mul]
  have hl : liminf (fun m => ENNReal.ofReal (∫ v, cutCost s m v)) atTop ≤
      ENNReal.ofReal (I^2) :=
    liminf_le_of_frequently_le (Eventually.frequently
      (Eventually.of_forall fun m => ENNReal.ofReal_le_ofReal (hh m).2))
  obtain ⟨hj,hb⟩ := KacDiagonal.fatou_limit (fun m => (hh m).1)
    (fun m => ae_of_all _ (cutCost_nonneg hp m)) ht (hl.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨hj,(ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp (hb.trans hl)⟩

theorem Fisher.hardy (h : Fisher s I) (hI : 0 ≤ I) (hs : ContDiff ℝ ∞ s)
    (hp : ∀ v, 0 < s v) (hi : Integrable s) : Hardy s (I^2) :=
  fisher_hardy (hs.differentiable (by simp)) hp hi (h.information hI hs hp hi).1
    (h.information hI hs hp hi).2

end FengWangKac.Sharp.Cross
