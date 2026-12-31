import FengWangKac.BoltzmannHSLtTests
import FengWangKac.BoltzmannBoundedEvolution
import FengWangKac.BoltzmannDissipationCS

/-! # Uniform action bound from the initial relative entropy -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.PairLimit
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}


open Appendix.Regularized Viscosity
open Partial.Smoothing
variable {P : Scheme b γ f} {Z : ∀ n, ℝ → State n}
variable {J₁ J₂ : Pair → ℝ} {X₁ X₂ : Configuration n → ℝ} {i₁ i₂ : Fin n}

variable {W₀ W' : Rate} {F F' : Event → ℝ} {X₀ : Spin}
variable {V₀ : Event} {M₀ : ℝ≥0∞}


namespace Action

def cost (f : Velocity → ℝ) := ∫ v, f v * initialLog f v

theorem initial_cost (hf : LogSlice f c C a A L) (hn : 2 ≤ n) (hw : W₀.pair.Bounded K) :
    normalizedEntropy (hf.datum.initial n) (tensorDensity baseThermal) = cost f := by
  have hx : ParticleLaw f C a (hf.datum.initial n) := by
    simpa only [GaussianDatum.boundedFlow,Form.flow_zero] using hf.datum.bounded_law hn hw le_rfl
  have h₁ := hx.entropy_reference hf.bounds.upper_pos hf.bounds.decay hf.density hf.bounds
  have h₂ := hx.entropy_reference hf.bounds.upper_pos hf.bounds.decay
    baseThermal_density baseThermal_bounds
  have hr : Integrable (fun v => f v * initialLog f v) := by
    have ha := log_cross hf.density hf.bounds hf.density hf.bounds
    have hb := log_cross hf.density hf.bounds baseThermal_density baseThermal_bounds
    apply (ha.sub hb).congr
    filter_upwards with v
    simp only [Pi.sub_apply,initialLog,logDensity]
    ring
  have hh := entropy_difference hf.density h₁ h₂
  rw [normalizedEntropy_congr_left (hf.datum.initial_ae n),normalizedEntropy_self] at hh
  have he : expectation (hf.datum.initial n) (sampleMean (initialLog f)) = cost f := by
    refine Eq.trans ?_ (tensor_sampleMean hf.density (show 0 < n by omega) hr).2
    exact integral_congr_ae ((hf.datum.initial_ae n).mono fun _ h => congrArg (· * _) h)
  rw [he] at hh
  linarith

theorem integral_cost (hf : LogSlice f c C a A L) (hn : 2 ≤ n) (hw : W₀.pair.Bounded K)
    (hs : 0 ≤ s) (ht : s ≤ t) :
    let X := hf.datum.boundedFlow hn hw
    IntervalIntegrable (fun r => entropyLoss W₀ (X r)) volume s t ∧
      (∫ r in s..t, entropyLoss W₀ (X r)) ≤ cost f := by
  intro X
  obtain ⟨hi,he⟩ := hf.thermal_balance hn hw (hs.trans ht)
  have hj := (hf.thermal_balance hn hw hs).1
  have hk := hj.symm.trans hi
  have hp := ((hf.datum.bounded_law hn hw (hs.trans ht)).entropy_reference
    hf.bounds.upper_pos hf.bounds.decay baseThermal_density baseThermal_bounds).entropy_nonneg
  have hm : 0 ≤ ∫ r in (0:ℝ)..s, entropyLoss W₀ (X r) := by
    apply intervalIntegral.integral_nonneg hs
    intro r hr
    exact (hf.barriers hn hw hr.1).loss_nonneg hf.bounds
      (hf.datum.bounded_law hn hw hr.1).integrable hn hw
  refine ⟨hk,?_⟩
  rw [LogSlice.thermalDrop,initial_cost hf hn hw] at he
  rw [← intervalIntegral.integral_add_adjacent_intervals hj hk] at he
  unfold X at hm ⊢
  linarith only [hp,hm,he]

end Action

end Continuation.PairLimit
end FengWangKac.Boltzmann
