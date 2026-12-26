import FengWangKac.WeightedContinuumMixed
import FengWangKac.DissipationCutoffPair

/-!
# Testing the pair field at a fixed second velocity

Integrate only in the first velocity. The two diagonal terms vanish
by the centered moments of the density and of its relative score.
The mixed term gives a linear function of the second velocity, so the
remaining equation can be tested against that function separately.
-/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac.Continuum

variable {f : Velocity → ℝ} {p : Velocity → Velocity} {D : ℝ}

def angularMoment (f : Velocity → ℝ) (p : Velocity → Velocity) (v : Velocity) :=
  f v • (‖v‖ ^ 2 • p v - ⟪v,p v⟫_ℝ • v)

theorem Data.angularMoment_int (h : Data f p D) : Integrable (angularMoment f p) :=
  h.mixed_centered_int

theorem Data.cross_test_int (h : Data f p D) (x y : Velocity) :
    Integrable (fun v => ⟪cross v x,cross v y⟫_ℝ * f v) := by
  refine h.integrable_mul (by decide : 2 ≤ 4) (M := ‖x‖ * ‖y‖)
    ((continuous_cross continuous_id continuous_const).inner
      (continuous_cross continuous_id continuous_const)) ?_
  intro v
  rw [Real.norm_eq_abs]
  have hv (z : Velocity) : ‖cross v z‖ ≤ bracket v * ‖z‖ :=
    (norm_cross_le v z).trans (mul_le_mul_of_nonneg_right (norm_le_bracket v) (norm_nonneg _))
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hv x) (hv y) (norm_nonneg _)
    ((norm_nonneg _).trans (hv x))).trans_eq (by ring))

def probe (f : Velocity → ℝ) (p : Velocity → Velocity) (w q v : Velocity) :=
  -⟪difference p (v,w),cross v q⟫_ℝ * f v

theorem Data.probe_identity (h : Data f p D) (hz : Centered f p)
    (ha : (∫ v, angularMoment f p v) = 0) (w q : Velocity) :
    Integrable (probe f p w q) ∧ (∫ v, probe f p w q v) =
      (∫ v, ⟪cross v (p w),cross v q⟫_ℝ * f v) + ⟪q,mixedMap f p w⟫_ℝ := by
  let L := innerSL ℝ q
  let J := (innerSL ℝ (cross w (p w))).comp (cross.flip q).toContinuousLinearMap
  have he : probe f p w q = fun v => ⟪cross v (p w),cross v q⟫_ℝ * f v +
      L (⟪v,w⟫_ℝ • (f v • p v)) - ⟪w,q⟫_ℝ * (⟪v,p v⟫_ℝ * f v) -
      L (angularMoment f p v) - J (f v • v) := by
    funext v
    change -⟪cross (v-w) (p v-p w),cross v q⟫_ℝ * f v = _ + ⟪q,_⟫_ℝ - _ -
      ⟪q,angularMoment f p v⟫_ℝ - ⟪cross w (p w),cross (f v • v) q⟫_ℝ
    simp only [angularMoment,cross_inner,inner_sub_left,inner_sub_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_comm (p v) q,
      real_inner_comm (p v) v,real_inner_comm v q,real_inner_comm w v]
    ring
  have h₁ := h.cross_test_int (p w) q
  have h₂ := L.integrable_comp (h.mixedMap_int w)
  have h₃ := h.trace_int.const_mul ⟪w,q⟫_ℝ
  have h₄ := L.integrable_comp h.angularMoment_int
  have h₅ := J.integrable_comp h.velocity_int
  rw [he]
  refine ⟨(((h₁.add h₂).sub h₃).sub h₄).sub h₅,?_⟩
  have he₁ := integral_sub (((h₁.add h₂).sub h₃).sub h₄) h₅
  have he₂ := integral_sub ((h₁.add h₂).sub h₃) h₄
  have he₃ := integral_sub (h₁.add h₂) h₃
  simp only [Pi.add_apply,Pi.sub_apply] at he₁ he₂ he₃
  simp only
  rw [he₁]
  rw [he₂,he₃,integral_add h₁ h₂,integral_const_mul,hz.trace,
    L.integral_comp_comm (h.mixedMap_int w),L.integral_comp_comm h.angularMoment_int,
    J.integral_comp_comm h.velocity_int,hz.velocity,ha,map_zero,map_zero,mul_zero,sub_zero,
    sub_zero,sub_zero,h.mixedMap_apply]
  rfl

end FengWangKac.Continuum
