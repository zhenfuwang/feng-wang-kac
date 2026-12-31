import FengWangKac.BoltzmannHSUeScale

/-! # At contact the damping controls both the large-velocity factor and the angular error -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
open Third
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

open Continuation

theorem Barrier.radial (hB : Barrier b d M ν₀ l γ T c A B) (hh : 0 < h) (ht : t ∈ Ioc 0 T)
    (hM : 0 ≤ M) (hu : B*h^r*h^(gain ν₀) < t*s)
    (hv : s ≤ budget 8 (d+2) M*h^r*Decay.tail 8 v) :
    radius v^4*h^(gain ν₀) ≤ 81 := by
  have hi := budget_nonneg 8 (d+2) hM
  have hp := hB.positive
  have ht' := mul_le_mul_of_nonneg_left hv ht.1.le
  have hw := tail_pos 8 v
  have hr := (mul_le_mul_of_nonneg_right ht.2 hi).trans hB.tail
  have he : h^(gain ν₀) ≤ Decay.tail 8 v := by
    apply (mul_le_mul_iff_right₀ (show 0 < B*h^r by positivity)).mp
    linarith only [hu,ht',mul_le_mul_of_nonneg_right hr (show 0 ≤ h^r*Decay.tail 8 v by positivity)]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (radial_tail v)

theorem Barrier.average_lower (hB : Barrier b d M ν₀ l γ T c A B)
    (hh : h ∈ Ioc 0 1) (ht : t ∈ Ioc 0 T) (hM : 0 ≤ M) (hν : ν₀ ∈ Ioo (0:ℝ) 2)
    (hu : B*h^r*h^(gain ν₀) < t*s) :
    (Third.mass/2)*B*h^r*h^(gain ν₀) ≤
      t*(Third.mass*s - 8192*(h/window h)*(budget 8 (d+2) M*h^r)*polynomialMass) := by
  have hp := polynomialMass_nonneg
  have hk := hB.positive
  have hm := Third.mass_pos
  have hh₀ := hh.1
  have hi := budget_nonneg 8 (d+2) hM
  have hv := (mul_le_mul_of_nonneg_right
    (show 8192*t*budget 8 (d+2) M ≤ 8192*T*budget 8 (d+2) M by gcongr; exact ht.2) hp).trans
      hB.average
  have hw : h/window h ≤ h^(gain ν₀) := by
    rw [ratio_eq hh.1]
    exact Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 (gain_range hν).2.le
  have hj := mul_le_mul hv hw (by rw [ratio_eq hh.1]; positivity) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hj (show 0 ≤ h^r by positivity),mul_lt_mul_of_pos_left hu hm]

theorem Barrier.lower (hB : Barrier b d M ν₀ l γ T c A B)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hh : Small h) (ht : t ∈ Ioc 0 T)
    (hc : 0 < c) (hM : 0 ≤ M) (hu : B*h^(order (d+2) α)*h^(gain ν₀) < t*s) :
    coefficient ν₀ l c A*B * h^(target d α ν₀) ≤ h^(gain ν₀)*
      (t*((angleMeasure b).real (band (window h))*debit d α M c A h (window h) s)) := by
  have h₀ := hh.1.1
  have hl := hb.lower_pos
  have hm := Third.mass_pos
  have hp := hB.positive
  have hi := hB.average_lower hh.1 ht hM hb.exponent hu
  have hj := mul_le_mul (window_measure hb hh) hi (by positivity) (by positivity)
  have he := mul_le_mul_of_nonneg_left hj
    (show 0 ≤ compactFloor c A * h^(gain ν₀) from
      mul_nonneg (compactFloor_pos hc A).le (by positivity))
  rw [← gain_identity h₀]
  exact le_trans (le_of_eq (by unfold coefficient; ring)) (he.trans_eq (by unfold debit; ring))

end Appendix.ClassicalUpgrade.HigherOrder
end FengWangKac.Boltzmann
