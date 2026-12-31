import FengWangKac.BoltzmannHSLzPolar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # The collision kernel dominates restricted angular averaging -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


theorem angle_ac (e : Direction) :
    Measure.QuasiMeasurePreserving (fun d => arccos (dot e d)) surface volume := by
  refine ⟨measurable_arccos.comp (measurable_dot e),?_⟩
  rw [polar_map,angle_density]
  exact (withDensity_absolutelyContinuous _ _).trans (Measure.restrict_le_self.absolutelyContinuous)

theorem angle_chord (e d : Direction) :
    arccos (dot e d) ≤ 2 * ‖(e:Velocity)-(d:Velocity)‖ := by
  let t := arccos (dot e d)
  have ht : 0 ≤ t := arccos_nonneg _
  have hu : t ≤ π := arccos_le_pi _
  have hc : sin (t/2) ≤ ‖(e:Velocity)-(d:Velocity)‖ / 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow,sin_sq_eq_half_sub,two_mul,add_halves,norm_sub_sq_real,unit_norm,unit_norm,
      show cos t = dot e d from cos_arccos (abs_le.mp (abs_dot e d)).1 (abs_le.mp (abs_dot e d)).2,dot]
    exact (by linarith)
  have hl : t/π ≤ sin (t/2) := by
    simpa using mul_le_sin (x := t/2) (by linarith) (by linarith)
  have hz := (div_le_iff₀ pi_pos).mp (hl.trans hc)
  change t ≤ _
  linarith [mul_le_mul_of_nonneg_left pi_le_four (norm_nonneg ((e:Velocity)-(d:Velocity)))]

def polarConstant (l ν₀ : ℝ) : ℝ := 4*π*2^(1+ν₀)/l

theorem polarConstant_pos (hl : 0 < l) (ν₀ : ℝ) : 0 < polarConstant l ν₀ := by
  unfold polarConstant
  positivity

theorem polar_lower (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : 2*π*sin t*b (cos t) = β t) (ht : t ∈ Ioc (0:ℝ) (π/2))
    (hd : 0 < δ) (hx : t ≤ 2*δ) :
    1 ≤ polarConstant l ν₀ * δ^2 * δ^ν₀ * b (cos t) := by
  have hl := hb.lower_pos
  have h₁ : l*(2*δ)^(-1-ν₀) ≤ 4*π*δ*b (cos t) := calc
    _ ≤ l*t^(-1-ν₀) := mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos ht.1 hx (by linarith [hb.exponent.1])) hl.le
    _ ≤ β t := hb.lower t ht
    _ ≤ _ := by
      rw [← he]
      apply mul_le_mul_of_nonneg_right _ (b.nonneg _)
      linarith [mul_le_mul_of_nonneg_left ((sin_le ht.1.le).trans hx) pi_pos.le]
  rw [show (-1-ν₀) = -(1+ν₀) by ring,rpow_neg (by positivity),← div_eq_mul_inv,
    div_le_iff₀ (by positivity),mul_rpow (by norm_num) hd.le,rpow_add hd 1 ν₀,rpow_one] at h₁
  unfold polarConstant
  field_simp
  linarith only [h₁]

theorem cap_kernel (hb : PowerAngles b β ν₀ (π/2) l D)
    (hd : δ ∈ Ioc (0:ℝ) (1/4)) (e : Direction) :
    ∀ᵐ d : Direction ∂surface, e ∈ HSL.cap (d:Velocity) δ →
      1 ≤ polarConstant l ν₀ * δ^2 * δ^ν₀ * b (dot e d) := by
  have h := (ae_restrict_iff' measurableSet_Ioc).mp (kernel_density hb)
  have h₀ : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
  filter_upwards [(angle_ac e).ae h,(angle_ac e).ae h₀] with d he ht
  intro hc
  have hx := (angle_chord e d).trans
    (mul_le_mul_of_nonneg_left (show ‖(e:Velocity)-(d:Velocity)‖ ≤ δ from hc) (by norm_num))
  have hh : arccos (dot e d) ∈ Ioc (0:ℝ) (π/2) :=
    ⟨lt_of_le_of_ne (arccos_nonneg _) ht.symm,by linarith [hd.2,two_le_pi]⟩
  have hi := polar_lower hb (he hh) hh hd.1 hx
  rwa [cos_arccos (abs_le.mp (abs_dot e d)).1 (abs_le.mp (abs_dot e d)).2] at hi

end Fisher.LocalCap
end FengWangKac.Boltzmann
