import FengWangKac.BoltzmannHSLkOrdered

/-! # Integrability of damped energies and their radial dissipation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Uniform
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ}


theorem bracket_energy (v : Velocity) : bracket v ^ 2 = linearEnergy v := bracket_sq _

theorem energy_one (v : Velocity) : 1 ≤ linearEnergy v := by
  rw [← bracket_energy]
  exact one_le_pow₀ (bracket_ge_one _)

theorem test_pos (hs : 0 ≤ s) (n : ℕ) (v : Velocity) : 0 < test n s v :=
  shape_pos hs (linearEnergy_pos _) _

theorem test_le (hs : 0 ≤ s) (n : ℕ) (v : Velocity) : test n s v ≤ power (n + 6) v := by
  rw [power_eq]
  exact shape_upper hs (linearEnergy_pos _) n

theorem test_meas (n : ℕ) (s : ℝ) : Measurable (test n s) := by
  unfold test shape linearEnergy
  fun_prop

theorem test_int (hf : LogSlice f c C a A L) (hs : 0 ≤ s) (n : ℕ) :
    Integrable (fun v => test n s v * f v) := by
  refine (weight_int hf (by omega : 0 < 2 * (n + 6))).mono'
    ((test_meas n s).mul hf.continuous.measurable).aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (mul_pos (test_pos hs n v) (hf.density.pos v)).le]
  exact mul_le_mul_of_nonneg_right (test_le hs n v) (hf.density.pos v).le

def stored (n : ℕ) (s : ℝ) (f : Velocity → ℝ) (v : Velocity) :=
  drain n s (bracket v) * f v

def dissipation (n : ℕ) (s : ℝ) (f : Velocity → ℝ) := ∫ v, stored n s f v

theorem stored_meas (hf : Measurable f) (n : ℕ) (s : ℝ) :
    Measurable (stored n s f) := by
  unfold stored drain shape bracket
  fun_prop

theorem stored_pos (hf : PositiveDensity f) (hs : 0 ≤ s) (n : ℕ) (v : Velocity) :
    0 < stored n s f v := mul_pos (drain_pos hs (bracket_pos v) n) (hf.pos v)

theorem stored_le (hf : PositiveDensity f) (hs : 0 ≤ s) (n : ℕ) (v : Velocity) :
    stored n s f v ≤ test n s v * f v := by
  rw [stored, drain, ← test_eq]
  exact mul_le_mul_of_nonneg_right
    (div_le_self (test_pos hs n v).le (one_le_pow₀ (bracket_ge_one v))) (hf.pos v).le

theorem stored_int (hf : LogSlice f c C a A L) (hs : 0 ≤ s) (n : ℕ) :
    Integrable (stored n s f) := by
  refine (test_int hf hs n).mono'
    (stored_meas hf.continuous.measurable n s).aestronglyMeasurable ?_
  exact ae_of_all _ fun v => (Real.norm_of_nonneg
    (stored_pos hf.density hs n v).le).trans_le (stored_le hf.density hs n v)

theorem dissipation_nonneg (hf : PositiveDensity f) (hs : 0 ≤ s) (n : ℕ) :
    0 ≤ dissipation n s f := integral_nonneg fun v => (stored_pos hf hs n v).le

def bill (n : ℕ) (s α : ℝ) (f : Velocity → ℝ) (p : Pair) :=
  stored n s f p.1 * partnerCost α f p.1 p.2

theorem bill_nonneg (hf : PositiveDensity f) (hs : 0 ≤ s) (n : ℕ) (α : ℝ) (p : Pair) :
    0 ≤ bill n s α f p :=
  mul_nonneg (stored_pos hf hs n p.1).le (add_nonneg (weight_nonneg hf 2 p.2)
    (mul_nonneg (sq_nonneg _) (hf.pos p.2).le))

theorem bill_meas (hf : Measurable f) (n : ℕ) (s α : ℝ) :
    Measurable (bill n s α f) := by
  have hm := stored_meas hf n s
  have hb : Continuous bracket := by unfold bracket; fun_prop
  have hr := continuous_speed.measurable
  unfold bill partnerCost Relaxation.weight
  fun_prop

theorem bill_mean (hf : LogSlice f c C a A L) (hs : 0 ≤ s) (hα : VerySoft α)
    (hB : Expected volume (fun w => f w ^ 3) B) (n : ℕ) :
    Expected volume (bill n s α f) ((moment 2 f + radialCost α B) * dissipation n s f) := by
  have hm := bill_meas hf.continuous.measurable n s α
  have hi (v : Velocity) : Expected volume (fun w => bill n s α f (v,w))
      (stored n s f v * (moment 2 f + radialCost α B)) :=
    (partner_mean hf hα hB v).scale (stored_pos hf.density hs n v).le
  have hj := (stored_int hf hs n).const_mul (moment 2 f + radialCost α B)
  have he (v : Velocity) : (∫ w, bill n s α f (v,w)) ≤
      (moment 2 f + radialCost α B) * stored n s f v := (hi v).le.trans_eq (mul_comm _ _)
  have hk : Integrable (fun v => ∫ w, bill n s α f (v,w)) := by
    refine hj.mono' hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (integral_nonneg fun w => bill_nonneg hf.density hs n α (v,w))]
    exact he v
  have hh : Integrable (bill n s α f) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun v => (hi v).integrable, ?_⟩
    simp_rw [Real.norm_of_nonneg (bill_nonneg hf.density hs n α _)]
    exact hk
  exact ⟨hh,(integral_prod _ hh).trans_le ((integral_mono hk hj he).trans_eq
    (integral_const_mul _ _))⟩

end Continuation.Uniform
end FengWangKac.Boltzmann
