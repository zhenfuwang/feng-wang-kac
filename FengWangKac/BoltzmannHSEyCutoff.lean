import FengWangKac.BoltzmannHSEyRadius
import FengWangKac.BoltzmannPacketZoom

/-! # A velocity cutoff at an arbitrary center and scale -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Critical
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}

def mask (v : Velocity) (r : ℝ) := Packets.zoom r⁻¹ v (fluxCutoff 2)

theorem mask_smooth (v : Velocity) (r : ℝ) : ContDiff ℝ ∞ (mask v r) :=
  Packets.zoom_smooth _ _ (fluxCutoff_smooth _)

theorem mask_unit (v : Velocity) (r : ℝ) (w : Velocity) : mask v r w ∈ Icc (0:ℝ) 1 :=
  ⟨fluxCutoff_nonneg _ _,fluxCutoff_le_one _ _⟩

theorem mask_one (hr : 0 < r) (hw : w ∈ closedBall v r) : mask v r w = 1 := by
  apply fluxCutoff_one
  have hh : ‖r⁻¹ • (w-v)‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,inv_mul_le_iff₀ hr,mul_one,
      ← dist_eq_norm]
    exact hw
  apply le_of_sq_le_sq _ zero_le_two
  rw [bracket_sq]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hh 2]

theorem mask_zero (hr : 0 < r) (hw : w ∉ closedBall v (4*r)) : mask v r w = 0 := by
  apply fluxCutoff_zero zero_lt_two
  apply le_trans _ (norm_le_bracket _)
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,le_inv_mul_iff₀ hr,← dist_eq_norm]
  rw [mem_closedBall,not_le] at hw
  linarith only [hw]

theorem mask_gradient :
    ∃ B ≥ (0:ℝ), ∀ r > 0, ∀ v w, ‖fderiv ℝ (mask v r) w‖ ≤ B/r := by
  obtain ⟨B,hB,h⟩ := fluxCutoff_uniform
  refine ⟨B,hB,fun r hr v w => ?_⟩
  rw [mask,(Packets.zoom_deriv (fluxCutoff_diff 2) _ _ _).fderiv,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hr).le,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (h 2 zero_lt_two _) hr.le

def localRoot (v : Velocity) (r : ℝ) (f : Velocity → ℝ) := mask v r * amplitude f

theorem localRoot_c1 (hf : LogSlice f c C a A L) (v : Velocity) (r : ℝ) :
    ContDiff ℝ 1 (localRoot v r f) :=
  ((mask_smooth v r).of_le (by simp)).mul (amplitude_c1 hf)

theorem localRoot_compact (f : Velocity → ℝ) (v : Velocity) (hr : 0 < r) :
    HasCompactSupport (localRoot v r f) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall v (4*r))
  intro w hw
  by_contra h
  apply hw
  rw [localRoot,Pi.mul_apply,mask_zero hr h,zero_mul]

theorem localRoot_zero (f : Velocity → ℝ) (hr : 0 < r) (hw : w ∉ closedBall v (4*r)) :
    energyDensity (localRoot v r f) w = 0 := by
  have he : localRoot v r f =ᶠ[𝓝 w] fun _ => 0 := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hw] with u hu
    rw [localRoot,Pi.mul_apply,mask_zero hr hu,zero_mul]
  rw [energyDensity,he.fderiv_eq,fderiv_const_apply,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]

end FengWangKac.Boltzmann.Continuation.Critical
