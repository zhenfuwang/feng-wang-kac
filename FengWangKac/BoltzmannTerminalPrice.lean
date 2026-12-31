import FengWangKac.BoltzmannTerminalCap

/-! # Integrability for the two changes of reference at a rough time slice -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Terminal
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}

/-- The slice can be unbounded. Only a Gaussian floor and finite entropy are used. -/
structure Base (f : Velocity → ℝ) (a d : ℝ) : Prop where
  positive : PositiveDensity f
  temp : 0 < a
  floor : 0 < d
  lower : ∀ v, d ≤ relativeProfile a f v
  finite : Integrable (fun v => f v * log (f v / thermal a 0 v))

/-- Unnormalized comparison densities, with an upper bound relative to the given slice. -/
structure Enclosed (f g : Velocity → ℝ) (a d B : ℝ) : Prop where
  meas : AEStronglyMeasurable g volume
  lower : ∀ v, thermal a 0 v*d ≤ g v
  upper : ∀ v, g v ≤ B*f v

def charge (f g : Velocity → ℝ) :=
  2 * velocityEntropy f g + log (∫ v, (g v)^2 / f v)

def envelope (f : Velocity → ℝ) (a d B : ℝ) (v : Velocity) :=
  |f v * log (f v / thermal a 0 v)| + (|log d| + B) * f v

theorem Base.envelope_int (hf : Base f a d) (B : ℝ) : Integrable (envelope f a d B) :=
  hf.finite.abs.add'' (hf.positive.integrable.const_mul _)

theorem Base.le (hf : Base f a d) (v : Velocity) : thermal a 0 v*d ≤ f v := by
  rw [mul_comm]
  exact (le_div_iff₀ ((thermal_density hf.temp 0).pos v)).mp (hf.lower v)

namespace Enclosed
variable (hg : Enclosed f g a d B)
include hg

theorem pos (hf : Base f a d) (v : Velocity) : 0 < g v :=
  (mul_pos ((thermal_density hf.temp 0).pos v) hf.floor).trans_le (hg.lower v)

theorem log_bound (hf : Base f a d) (v : Velocity) :
    ‖f v * log (f v / g v)‖ ≤ envelope f a d B v := by
  have hp := hf.positive.pos v
  have hq := hg.pos hf v
  have hm := (thermal_density hf.temp 0).pos v
  have hl := log_le_log (mul_pos hm hf.floor) (hg.lower v)
  rw [log_mul hm.ne' hf.floor.ne'] at hl
  have hu := (log_le_sub_one_of_pos (div_pos hq hp)).trans
    ((sub_le_self _ zero_le_one).trans ((div_le_iff₀ hp).mpr (hg.upper v)))
  rw [log_div hq.ne' hp.ne'] at hu
  rw [envelope,Real.norm_eq_abs,log_div hp.ne' hq.ne',log_div hp.ne' hm.ne']
  have h₀ := abs_nonneg (f v * (log (f v) - log (thermal a 0 v)))
  have hd := mul_nonneg (abs_nonneg (log d)) hp.le
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith only [h₀,hd,mul_le_mul_of_nonneg_left hu hp.le]
  linarith only [le_abs_self (f v * (log (f v) - log (thermal a 0 v))),
    mul_le_mul_of_nonneg_left hl hp.le,
    mul_le_mul_of_nonneg_right (neg_le_abs (log d)) hp.le,hq,hg.upper v]

theorem sq_bound (hf : Base f a d) (v : Velocity) :
    ‖(g v)^2 / f v‖ ≤ B^2 * f v := by
  have hp := hf.positive.pos v
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hp.le),div_le_iff₀ hp,
    mul_assoc,← sq,← mul_pow]
  exact pow_le_pow_left₀ (hg.pos hf v).le (hg.upper v) 2

theorem log_int (hf : Base f a d) : Integrable (fun v => f v * log (f v / g v)) := by
  have hm := hf.positive.integrable.1.aemeasurable
  exact (hf.envelope_int B).mono'
    (hm.mul (hm.div hg.meas.aemeasurable).log).aestronglyMeasurable (ae_of_all _ (hg.log_bound hf))

theorem sq_int (hf : Base f a d) : Integrable (fun v => (g v)^2 / f v) :=
  (hf.positive.integrable.const_mul (B^2)).mono'
    (((hg.meas.pow 2).aemeasurable.div hf.positive.integrable.1.aemeasurable).aestronglyMeasurable) (ae_of_all _ (hg.sq_bound hf))

theorem sq_pos (hf : Base f a d) : 0 < ∫ v, (g v)^2 / f v := by
  refine (integral_pos_iff_support_of_nonneg (fun v =>
    div_nonneg (sq_nonneg _) (hf.positive.pos v).le) (hg.sq_int hf)).mpr ?_
  rw [show Function.support (fun v => (g v)^2 / f v) = Set.univ from
    Set.eq_univ_of_forall fun v => (div_pos (sq_pos_of_pos (hg.pos hf v)) (hf.positive.pos v)).ne']
  exact isOpen_univ.measure_pos _ univ_nonempty

end Enclosed

end Continuation.Terminal
end FengWangKac.Boltzmann
