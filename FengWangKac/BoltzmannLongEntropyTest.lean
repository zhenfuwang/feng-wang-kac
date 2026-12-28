import FengWangKac.BoltzmannLongCutCover

/-! # Entropy tests and the nonnegative symmetrized production of one collision -/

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

def slopeBound (c C A : ℝ) := |log c|+|log C|+A+1

def entropySlope (f : Velocity → ℝ) (v : Velocity) := log (f v) + 1

theorem slope_test (hf : LogSlice f c C a A L) :
    QuadraticTest (entropySlope f) (slopeBound c C A) := by
  have ha := hf.bounds.exponent
  have hk : 0 ≤ slopeBound c C A := by unfold slopeBound; positivity
  refine ⟨hf.continuous.measurable.log.add measurable_const,hk,fun v => ?_⟩
  have hl := Real.log_le_log (mul_pos hf.bounds.lower_pos (exp_pos _)) (hf.bounds.lower v)
  rw [log_mul hf.bounds.lower_pos.ne' (exp_pos _).ne',log_exp] at hl
  have hh := Real.log_le_log (hf.density.pos v) (hf.bounds.upper_const v)
  rw [entropySlope,Real.norm_eq_abs,abs_le,linearEnergy]
  have hn : 0 ≤ slopeBound c C A - A := by unfold slopeBound; linarith [abs_nonneg (log c),abs_nonneg (log C)]
  have hx := mul_nonneg hn (sq_nonneg ‖v‖)
  unfold slopeBound at hx ⊢
  constructor
  · linarith only [hx,hl,neg_le_abs (log c),abs_nonneg (log C),ha]
  linarith only [hx,hh,le_abs_self (log C),abs_nonneg (log c),ha,
    mul_nonneg ha.le (sq_nonneg ‖v‖)]

def dissipationDensity (f : Velocity → ℝ) (x : Event) :=
  (product f f (after x) - product f f (before x)) *
    (log (product f f (after x)) - log (product f f (before x)))

def dissipationRate (b : Angular) (γ : ℝ) (f : Velocity → ℝ) :=
  (1/4:ℝ) * ∫ x, dissipationDensity f x ∂(full b γ).law

theorem dissipation_positive (hf : PositiveDensity f) (x : Event) :
    0 ≤ dissipationDensity f x := by
  unfold dissipationDensity
  rcases le_total (product f f (before x)) (product f f (after x)) with h|h
  · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (Real.log_le_log (product_pos hf _) h))
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
    (sub_nonpos.mpr (Real.log_le_log (product_pos hf _) h))

def entropyMove (f : Velocity → ℝ) (x : Event) :=
  product f f (before x) * collisionChange (entropySlope f) x

theorem entropy_change (hf : PositiveDensity f) (x : Event) :
    collisionChange (entropySlope f) x =
      log (product f f (after x)) - log (product f f (before x)) := by
  simp only [collisionChange,entropySlope,product,
    Real.log_mul (hf.pos _).ne' (hf.pos _).ne']
  ring

theorem reversal_identity (hf : PositiveDensity f) (x : Event) :
    dissipationDensity f x = -(entropyMove f x + entropyMove f (reversal x)) := by
  simp only [dissipationDensity,entropyMove,entropy_change hf,before_reverse,after_reverse]
  ring

end LongTime

end FengWangKac.Boltzmann
