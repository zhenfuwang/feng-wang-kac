import FengWangKac.BoltzmannStaticCharge

/-! # Lower and upper bounds for the angular integral of the logarithmic change -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Packets.Static
open JointEntropyPair Sharp Sharp.Rosenthal Sums Matching

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ l D c C a A L B K M R α r s t d δ ε : ℝ}
variable {f g : Velocity → ℝ} {μ : Measure Velocity} {H P Q : Set Velocity}
variable {V : Configuration n} {S U : Set (Configuration n)} {F G : Configuration n → ℝ}
variable {p : Pair} {E : Set Pair} {J : Pair → ℝ} {σ : Direction} {x : Attempt n}

def chargeRow (W : Rate) (K : ℝ) (H : Set Velocity) (i j : Fin n) (V : Configuration n) :=
  ∫ σ, W (extract i j V,σ) * charge K H V (collide i j V σ) ∂surface

theorem charge_abs (K : ℝ) (H : Set Velocity) (V Y : Configuration n) :
    |charge K H V Y| ≤ 2 * log 2 := by
  refine abs_le.mpr ⟨charge_floor _ _ _ _,?_⟩
  have h := boost_bounds H Y
  have h' := boost_bounds H V
  have hp := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  rw [charge]
  have he := Real.log_le_log (div_pos (zero_lt_one.trans_le h.1) (zero_lt_one.trans_le h'.1))
    ((div_le_self (zero_le_one.trans h.1) h'.1).trans h.2)
  exact (mul_le_mul_of_nonneg_left he (weight_bounds K H V).1).trans
    (mul_le_mul_of_nonneg_right (weight_bounds K H V).2 hp)

theorem charge_integrable (hw : W.pair.Bounded L) (hh : MeasurableSet H)
    (K : ℝ) (i j : Fin n) (V : Configuration n) :
    Integrable (fun σ => W (extract i j V,σ)*charge K H V (collide i j V σ)) surface := by
  have hi : Integrable (fun σ => W (extract i j V,σ)) surface := hw.integrable _
  have hm : Measurable (fun σ => W (extract i j V,σ)) :=
    W.measurable.comp measurable_prodMk_left
  refine (hi.mul_const (2*log 2)).mono'
    (hm.mul (charge_meas hh K V i j)).aestronglyMeasurable ?_
  filter_upwards with σ
  rw [norm_mul,Real.norm_of_nonneg (W.nonneg _),Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (charge_abs _ _ _ _) (W.nonneg _)

theorem chargeRow_floor (hw : W.pair.Bounded L) (hh : MeasurableSet H)
    (K : ℝ) (i j : Fin n) (V : Configuration n) :
    -(L*(2*log 2)) ≤ chargeRow W K H i j V := by
  have hi : Integrable (fun σ => W (extract i j V,σ)) surface := hw.integrable _
  have hp := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have he := integral_mono (hi.mul_const (-(2 * log 2)))
    (charge_integrable hw hh K i j V) (fun σ =>
      mul_le_mul_of_nonneg_left (charge_floor _ _ _ _) (W.nonneg _))
  rw [integral_mul_const,mul_neg] at he
  exact (neg_le_neg (mul_le_mul_of_nonneg_right (hw.bound _) (by positivity))).trans he

theorem chargeRow_nonneg (W : Rate) (K : ℝ) (i j : Fin n) (hv : V ∉ two H n) :
    0 ≤ chargeRow W K H i j V :=
  integral_nonneg fun _ => mul_nonneg (W.nonneg _) (charge_nonneg K hv _)

end Packets.Static

end FengWangKac.Boltzmann
