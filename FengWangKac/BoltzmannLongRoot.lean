import FengWangKac.BoltzmannLongSobolev
import FengWangKac.SharpFirstExhaust

/-! # Continuously differentiable square roots and their compact truncations -/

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

theorem log_c1 (h : LogControl f L) : ContDiff ℝ 1 (logDensity f) := by
  refine contDiff_one_iff_fderiv.mpr ⟨h.diff,continuous_iff_continuousAt.mpr fun v => ?_⟩
  let R := linearEnergy v + 1
  have hR : 1 ≤ R := by unfold R linearEnergy; linarith [sq_nonneg ‖v‖]
  have hv : linearEnergy v < R := by unfold R; linarith
  have hc : Continuous linearEnergy := by unfold linearEnergy; fun_prop
  have hn : Tendsto (fun w => L*R*‖w-v‖) (𝓝 v) (𝓝 0) := by
    simpa using ((continuous_id.sub (continuous_const (y := v))).norm.continuousAt
      (x := v)).tendsto.const_mul (L*R)
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hn
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hv)] with w hw
  exact h.variation R hR w (le_of_lt hw) v hv.le

theorem slice_c1 (h : LogSlice f c C a A L) : ContDiff ℝ 1 f := by
  have he : (fun v => exp (logDensity f v)) = f :=
    funext fun v => Real.exp_log (h.density.pos v)
  exact he ▸ (log_c1 h.logControl).exp

def amplitude (f : Velocity → ℝ) (v : Velocity) := √(f v)

theorem amplitude_c1 (h : LogSlice f c C a A L) : ContDiff ℝ 1 (amplitude f) :=
  (slice_c1 h).sqrt (fun v => (h.density.pos v).ne')

def energyDensity (g : Velocity → ℝ) (v : Velocity) := ‖fderiv ℝ g v‖^2

def FisherBound (u : ℝ → Velocity → ℝ) (B : ℝ) :=
  ∀ t, 1 ≤ t → Expected volume (energyDensity (amplitude (u t))) B

def truncated (j : ℕ) (g : Velocity → ℝ) := Sharp.First.cutoff j * g

theorem truncated_c1 (hg : ContDiff ℝ 1 g) (j : ℕ) : ContDiff ℝ 1 (truncated j g) :=
  ((Sharp.First.cutoff_smooth j).of_le (by simp)).mul hg

theorem truncated_compact (j : ℕ) (g : Velocity → ℝ) : HasCompactSupport (truncated j g) :=
  (Sharp.First.cutoff_compact j).mul_right

theorem truncated_derivative (hg : ContDiff ℝ 1 g) (j : ℕ) (v : Velocity) :
    fderiv ℝ (truncated j g) v = Sharp.First.cutoff j v • fderiv ℝ g v +
      g v • fderiv ℝ (Sharp.First.cutoff j) v :=
  fderiv_mul ((Sharp.First.cutoff_smooth j).differentiable (by simp) v)
    (hg.differentiable le_rfl v)

theorem truncated_eventually (hg : ContDiff ℝ 1 g) (v : Velocity) :
    ∀ᶠ j in atTop, truncated j g v = g v ∧
      energyDensity (truncated j g) v = energyDensity g v := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (bracket v))]
    with j hj
  have hv : bracket v ≤ j+1 := by linarith
  rw [energyDensity,truncated_derivative hg,energyDensity]
  simp only [truncated,Pi.mul_apply,Sharp.First.cutoff,
    fluxCutoff_one hv,fluxCutoff_derivative_zero hv,one_smul,smul_zero,add_zero,one_mul,and_self]

end LongTime

end FengWangKac.Boltzmann
