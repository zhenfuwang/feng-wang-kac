import FengWangKac.BoltzmannHSUdRadius

/-! # A lower bound on the time-weighted damping at contact -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.Third
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
open Continuation

theorem average_lower (hb : Budget b ν₀ l γ M T c C a A L B)
    (hh : h ∈ Ioc 0 1) (ht : t ∈ Ioc 0 T) (hM : 0 < M)
    (hu : B*h^2*h^(regularity ν₀ a A) < t*r) :
    (mass/2)*B*h^2*h^(regularity ν₀ a A) ≤
      t*(mass*r - 8192*(h/window h)*(M*h^2)*polynomialMass) := by
  have hp := polynomialMass_nonneg
  have hB := hb.positive
  have ht₀ := ht.1
  have hm := mass_pos
  have hh₀ := hh.1
  have hv := (mul_le_mul_of_nonneg_right
    (show 8192*t*M ≤ 8192*T*M by gcongr; exact ht.2) hp).trans hb.average
  have hw : h/window h ≤ h^(regularity ν₀ a A) := by
    rw [ratio_eq hh.1]
    exact Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 (min_le_left _ _)
  have hi := mul_le_mul hv hw (by rw [ratio_eq hh.1]; positivity) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hi (sq_nonneg h),mul_lt_mul_of_pos_left hu hm]

theorem damping_lower (hb : Budget b ν₀ l γ M T c C a A L B)
    (ha : PowerAngles b β ν₀ (π/2) l D) (hf : LogSlice f c C a A L)
    (m : Mesh x y z h) (hh : Small h) (ht : t ∈ Ioc 0 T) (hM : 0 < M)
    (hu : B*h^2*h^(regularity ν₀ a A) < t*cube x y z f v) :
    factor ν₀ l c A*B * h^(2-ν₀/2) ≤
      t*((angleMeasure b).real (band (window h)) *
        damping c A v h (window h) M (cube x y z f v)) := by
  have hh₀ := hh.1.1
  have hB := hb.positive
  have hl := ha.lower_pos
  have hc := hf.bounds.lower_pos
  have hm := mass_pos
  have hi := radius hf m ht hB hb.spatial hu
  have hj := average_lower hb m.scale ht hM hu
  have hw := mul_le_mul (window_measure ha hh) hi (by positivity) (by positivity)
  have hu' := mul_le_mul hw hj (by positivity) ((by positivity : 0 ≤
    l*2^(-1-ν₀)*h^(-(3/4)*ν₀)*((c*exp (-(2*A)))*h^(regularity ν₀ a A*(32*A/a)))).trans hw)
  have hf₀ := factor_pos hl hc ν₀ A
  refine (mul_le_mul_of_nonneg_left (scale_comparison hf.bounds.decay hf.bounds.exponent m.scale ν₀)
    (by positivity : 0 ≤ factor ν₀ l c A*B)).trans ?_
  exact le_trans (le_of_eq (by unfold factor; ring)) (hu'.trans_eq (by unfold damping; ring))

end Appendix.ClassicalUpgrade.Third
end FengWangKac.Boltzmann
