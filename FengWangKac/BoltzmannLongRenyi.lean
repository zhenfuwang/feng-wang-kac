import FengWangKac.BoltzmannLongContraction
import FengWangKac.BoltzmannThermalTest
import FengWangKac.BoltzmannTransfer

/-! # One-sided Gaussian control of the change of reference at late times -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}

structure Floor (g : Velocity → ℝ) (d D : ℝ) : Prop where
  amplitude : 0 < d
  exponent : 0 < D
  lower : ∀ v, bell d D v ≤ g v

theorem floor_of_bounds (h : TwoGaussians g d M l D) : Floor g d D :=
  ⟨h.lower_pos,h.exponent,h.lower⟩

theorem upper_datum (hf : PositiveDensity f) (h : TwoGaussians f c C a A) :
    GaussianDatum f C a :=
  ⟨h.upper_pos,h.decay,hf.integrable,hf.mass,
    ae_of_all _ fun v => ⟨(hf.pos v).le,h.upper v⟩⟩

def allowance (C d r : ℝ) := C * exp (r * (log C - log d))

def price (C a d r : ℝ) :=
  ∫ v : Velocity, allowance C d r * exp (-(a/2) * ‖v‖^2)

theorem one_sided (hf : PositiveDensity f) (hg : PositiveDensity g)
    (hc : GaussianDatum f C a) (hd : Floor g d D) (hr : 0 ≤ r) (hs : r*D ≤ a/2) :
    Integrable (renyiIntegrand r f g) ∧ renyiMoment r f g ≤ price C a d r := by
  have hu : renyiIntegrand r f g ≤ᵐ[volume] fun v =>
      allowance C d r * exp (-(a/2)*‖v‖^2) := by
    filter_upwards [hc.bounds] with v hv
    have ht := log_le_log (hf.pos v) hv.2
    have hb := log_le_log (mul_pos hd.amplitude (exp_pos _)) (hd.lower v)
    rw [bell,log_mul hc.amplitude.ne' (exp_pos _).ne',log_exp] at ht
    rw [log_mul hd.amplitude.ne' (exp_pos _).ne',log_exp] at hb
    have hl : log (f v / g v) ≤ log C - log d + D * ‖v‖^2 := by
      rw [log_div (hf.pos v).ne' (hg.pos v).ne']
      linarith only [ht,hb,mul_nonneg hc.decay.le (sq_nonneg ‖v‖)]
    refine (mul_le_mul_of_nonneg_right hv.2 (exp_pos _).le).trans ?_
    rw [bell,allowance,mul_assoc,mul_assoc,← exp_add,← exp_add]
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) hc.amplitude.le
    linarith only [mul_le_mul_of_nonneg_left hl hr,mul_le_mul_of_nonneg_right hs (sq_nonneg ‖v‖)]
  have hi := (gaussian_integrable_velocity (half_pos hc.decay)).const_mul (allowance C d r)
  have hj : Integrable (renyiIntegrand r f g) := by
    refine hi.mono' (hf.integrable.aemeasurable.mul
      (((hf.integrable.aemeasurable.div hg.integrable.aemeasurable).log).const_mul r).exp
      ).aestronglyMeasurable ?_
    filter_upwards [hu] with v hv
    exact (Real.norm_of_nonneg (mul_nonneg (hf.pos v).le (exp_pos _).le)).trans_le hv
  exact ⟨hj,integral_mono_ae hj hi hu⟩

end LongTime

end FengWangKac.Boltzmann
