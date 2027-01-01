import FengWangKac.BoltzmannScaleSumError

/-! # Simultaneous estimates at arbitrary velocity centers -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace ScaleSum
open Appendix.Regularized Fisher Fisher.LocalCap Fisher.Clipped
open Higher (basis norm_basis)
open Fisher.LocalCap.Nested.Endpoint.Polynomial
open LocalMass LocalMass.Interior
open LogPeak
open MassTime (radius_pos radius_one)
local notation "dy" => MassTime.radius

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i k j₀ : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y H N Z G E Q p q θ c₀ A₀ R₀ L₀ j σ : ℝ}
variable {W : ℕ → ℝ} {X₀ : ℕ → Velocity} {Z₀ : ℝ → ℝ}
variable {μ : Measure ℝ} {a₀ a₁ a₂ a₃ a₄ : ℝ}

def tested (f : Velocity → ℝ) (j ν₀ : ℝ) (x : Velocity) (i : ℕ) (v : Velocity) :=
  dy i ^ (-(2+ν₀)) * ((bracket x ^ j)^3 * (closedBall x (dy i)).indicator f v)

def drift (f g : Velocity → ℝ) (x : Velocity) (j p ν₀ : ℝ) (i : ℕ) (v : Velocity) :=
  ((bracket x ^ j)^3 * dy i^(2*p-2-ν₀)) * localFlux f g p (dy i) x v

theorem drift_zero (hg : Cutoff g x K) (hf : LogSlice f c C a A L)
    (hp : 1 < p) (j ν₀ : ℝ) (i : ℕ) : Expected volume (drift f g x j p ν₀ i) 0 := by
  have hx := bracket_pos x
  have hr := radius_pos i
  exact ((localFlux_expected hg hf hp hr).scale (by positivity :
    0 ≤ (bracket x ^ j)^3 * dy i^(2*p-2-ν₀))).trans (by simp)

theorem one_bound (hg : Cutoff g x K) (hf : LogSlice f c C a A L)
    (hp : 1 < p) (hu : 2*p < 3) (hk : j*3 ≤ k) (ν₀ : ℝ) (i : ℕ) (v : Velocity) :
    3*slack p*tested f j ν₀ x i v ≤ 2^p *
      (drift f g x j p ν₀ i v +
        3^k * Relaxation.weight k f v * rate K p ν₀ ‖logGradient f v‖ i) := by
  have hx := bracket_pos x
  have he := mul_le_mul_of_nonneg_left (scale_bound hg hf hp hu ν₀ i v)
    (by positivity : 0 ≤ (bracket x ^ j)^3)
  have hw := mul_le_mul_of_nonneg_right
    (center hk (fun v => (hf.density.pos v).le) x v)
    (rate_nn hg.nonneg hu (norm_nonneg (logGradient f v)) ν₀ i)
  unfold tested drift rate at *
  linarith only [he,mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (2:ℝ)^p)]

theorem all_bounds (hf : LogSlice f c C a A L) (hn : 0 < ν₀)
    (hp : 2+ν₀ < 2*p) (hu : 2*p < 3) (hk : j*3 ≤ k) (hK : 0 ≤ K)
    (Y₀ : ℕ → Velocity → ℝ) (hg : ∀ i, Cutoff (Y₀ i) (X₀ i) K) (n : ℕ) (v : Velocity) :
    3*slack p*(∑ i ∈ Finset.range n, tested f j ν₀ (X₀ i) i v) ≤
      2^p*((∑ i ∈ Finset.range n, drift f (Y₀ i) (X₀ i) j p ν₀ i v) +
        3^k*(remainder K p ν₀ * Relaxation.weight k f v +
          3*price p ν₀ * ScorePower.target k ν₀ f v)) := by
  have he := Finset.sum_le_sum (s := Finset.range n) fun i _ =>
    one_bound (hg i) hf (by linarith : 1 < p) hu hk ν₀ i v
  simp only [← Finset.mul_sum,Finset.sum_add_distrib] at he
  refine he.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity))
  have hv := bracket_pos v
  have hm := hf.density.pos v
  refine (mul_le_mul_of_nonneg_left (rate_sum hn hp hu hK (norm_nonneg (logGradient f v)) n)
    (by unfold Relaxation.weight; positivity : 0 ≤ 3^k * Relaxation.weight k f v)).trans_eq ?_
  unfold ScorePower.target ScorePower.magnitude Relaxation.weight
  ring

end ScaleSum
end FengWangKac.Boltzmann.Continuation.Viscosity
