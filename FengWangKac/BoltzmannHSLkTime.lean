import FengWangKac.BoltzmannHSLkProduction

/-! # A terminal polynomial moment with a backwards time weight -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Uniform
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ}


def remaining (ρ T t : ℝ) := ρ * (T - t)

def timed (n : ℕ) (ρ T : ℝ) (u : ℝ → Velocity → ℝ) (t : ℝ) :=
  ∫ v, test n (remaining ρ T t) v * u t v

def growth (n : ℕ) (ρ s : ℝ) (v : Velocity) :=
  2 * ρ * test n s v / (linearEnergy v ^ 2 + s)

theorem remaining_nonneg (hρ : 0 ≤ ρ) (ht : t ≤ T) : 0 ≤ remaining ρ T t :=
  mul_nonneg hρ (sub_nonneg.mpr ht)

theorem terminal (n : ℕ) (ρ T : ℝ) (u : ℝ → Velocity → ℝ) :
    timed n ρ T u T = moment (2 * (n + 6)) (u T) := by
  simp only [timed,remaining,sub_self,mul_zero,test,shape_zero (linearEnergy_pos _) _]
  simp only [moment,Relaxation.weight,pow_mul,bracket_energy]

theorem initial (hf : LogSlice (u 0) c C a A L) (hρ : 0 ≤ ρ) (hT : 0 ≤ T) (n : ℕ) :
    timed n ρ T u 0 ≤ moment (2 * (n + 6)) (u 0) :=
  integral_mono (test_int hf (remaining_nonneg hρ hT) n)
    (weight_int hf (by omega : 0 < 2 * (n + 6))) fun v =>
      mul_le_mul_of_nonneg_right (test_le (remaining_nonneg hρ hT) n v)
        (hf.density.pos v).le

theorem timed_continuous (hu : LogSolution b γ u τ c C a A L) (hρ : 0 ≤ ρ)
    (hT : T ≤ τ) (n : ℕ) : ContinuousOn (timed n ρ T u) (Icc 0 T) := by
  have hm (t : ℝ) (ht : t ∈ Icc 0 T) :=
    hu.slice t (Icc_subset_Icc_right hT ht)
  have hi := power_bell (n + 6) hu.initial.bounds.decay C
  refine continuousOn_of_dominated (F := fun t v => test n (remaining ρ T t) v * u t v)
    (fun t ht => (test_int (hm t ht) (remaining_nonneg hρ ht.2) n).aestronglyMeasurable)
    ?_ hi ?_
  · intro t ht
    have hf := hm t ht
    filter_upwards with v
    rw [norm_mul, Real.norm_of_nonneg (hf.density.pos v).le]
    exact mul_le_mul (test_norm (remaining_nonneg hρ ht.2) n v) (hf.bounds.upper v)
      (hf.density.pos v).le (power_nonneg _ _)
  filter_upwards with v
  refine ContinuousOn.mul ?_ ((hu.continuous_time v).mono (Icc_subset_Icc_right hT))
  have hc : Continuous (remaining ρ T) := by unfold remaining; fun_prop
  exact continuousOn_const.div ((continuousOn_const.add hc.continuousOn).pow _)
    (fun t ht => by
      have := remaining_nonneg hρ ht.2
      have := linearEnergy_pos v
      positivity)

theorem test_derivative (hρ : 0 ≤ ρ) (ht : t ≤ T) (n : ℕ) (v : Velocity) :
    HasDerivAt (fun r => test n (remaining ρ T r) v)
      (growth n ρ (remaining ρ T t) v) t := by
  have hs := remaining_nonneg hρ ht
  have hx := linearEnergy_pos v
  have h : HasDerivAt (remaining ρ T) (-ρ) t := by
    simpa [remaining] using ((hasDerivAt_id' t).const_sub T).const_mul ρ
  have hd := ((hasDerivAt_const t (linearEnergy v ^ 2)).fun_add h).fun_pow 2
  convert (hasDerivAt_const t (linearEnergy v ^ (n + 10))).fun_div hd (by positivity) using 1
  norm_num [growth, test, shape]
  field_simp

theorem growth_nonneg (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (n : ℕ) (v : Velocity) :
    0 ≤ growth n ρ s v :=
  div_nonneg (mul_nonneg (mul_nonneg zero_le_two hρ) (test_pos hs n v).le)
    (add_nonneg (sq_nonneg _) hs)

theorem growth_le (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (n : ℕ) (v : Velocity) :
    growth n ρ s v ≤ 2 * ρ * drain n s (bracket v) := by
  rw [growth, drain, ← test_eq, ← mul_div_assoc]
  have hv : bracket v ^ 3 ≤ linearEnergy v ^ 2 := by
    rw [← bracket_energy, ← pow_mul]
    exact pow_le_pow_right₀ (bracket_ge_one v) (by decide)
  have hp := test_pos hs n v
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos (bracket_pos v) 3)
    (hv.trans (le_add_of_nonneg_right hs))

theorem growth_bound (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (n : ℕ) (v : Velocity) :
    ‖growth n ρ s v‖ ≤ 2 * ρ * power (n + 6) v := by
  rw [Real.norm_of_nonneg (growth_nonneg hρ hs n v)]
  refine (growth_le hρ hs n v).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [drain, ← test_eq]
  exact (div_le_self (test_pos hs n v).le
    (one_le_pow₀ (bracket_ge_one v))).trans (test_le hs n v)

end Continuation.Uniform
end FengWangKac.Boltzmann
