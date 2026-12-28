import FengWangKac.BoltzmannLongWeak
import FengWangKac.BoltzmannAngularTensor
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Recovering axial displacement from the polar angle off the axis -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}

def polarAngle (v : Velocity) := arccos (projected v pole / ‖v‖)

theorem measurable_polarAngle : Measurable polarAngle := by
  unfold polarAngle projected
  fun_prop

theorem off_axis : ∀ᵐ v : Velocity ∂volume, transverse v pole ≠ 0 := by
  let E := Submodule.span ℝ {(pole : Velocity)}
  have he : E ≠ ⊤ := by
    intro h
    have hm : (equator : Velocity) ∈ E := by rw [h]; exact Submodule.mem_top
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hm
    have ht := pole_equator
    rw [dot,← ha,real_inner_smul_right,real_inner_self_eq_norm_sq,unit_norm,one_pow,mul_one] at ht
    have hn := unit_norm equator
    rw [← ha,ht,zero_smul,norm_zero] at hn
    exact zero_ne_one hn
  rw [ae_iff]
  refine measure_mono_null ?_ (Measure.addHaar_submodule volume E he)
  intro v hv
  exact Submodule.mem_span_singleton.mpr ⟨projected v pole,(sub_eq_zero.mp (not_not.mp hv)).symm⟩

theorem polar_relations (hv : transverse v pole ≠ 0) :
    0 < sin (polarAngle v) ∧
    ‖transverse v pole‖ * cos (polarAngle v) / sin (polarAngle v) = projected v pole := by
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr (by
    intro h
    exact hv (by simp [h,transverse,projected]))
  have hc : |projected v pole / ‖v‖| ≤ 1 := by
    rw [abs_div,abs_of_pos hn,div_le_iff₀ hn,one_mul]
    simpa only [unit_norm,mul_one] using abs_real_inner_le_norm v (pole : Velocity)
  have hs : sin (polarAngle v) = ‖transverse v pole‖ / ‖v‖ := by
    rw [polarAngle,sin_arccos,← Real.sqrt_sq (show 0 ≤ ‖transverse v pole‖ / ‖v‖ by positivity)]
    congr 1
    rw [div_pow,div_pow,transverse_norm]
    field_simp
  rw [hs]
  have hp := norm_pos_iff.mpr hv
  refine ⟨by positivity,?_⟩
  rw [polarAngle,Real.cos_arccos (abs_le.mp hc).1 (abs_le.mp hc).2]
  field_simp

def shiftAngle (v : Velocity) (t : ℝ) := polarAngle (t • (pole : Velocity) + v)

theorem shift_recover (hv : transverse v pole ≠ 0) (t : ℝ) :
    0 < sin (shiftAngle v t) ∧
    ‖transverse v pole‖ * cos (shiftAngle v t) / sin (shiftAngle v t) - projected v pole = t := by
  have hp : projected (t • (pole : Velocity) + v) pole = t + projected v pole := by
    rw [projected,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      unit_norm,one_pow,mul_one,projected]
  have he : transverse (t • (pole : Velocity) + v) pole = transverse v pole := by
    rw [transverse,hp,add_smul,transverse]
    abel
  obtain ⟨ha,hb⟩ := polar_relations (he.symm ▸ hv : transverse (t • (pole : Velocity) + v) pole ≠ 0)
  unfold shiftAngle
  rw [he,hp] at hb
  exact ⟨ha,by rw [hb,add_sub_cancel_right]⟩

end LongTime

end FengWangKac.Boltzmann
