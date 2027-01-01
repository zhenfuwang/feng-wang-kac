import FengWangKac.BoltzmannScaleSumTime
import FengWangKac.BoltzmannDelayedLogarithmic

/-! # A dyadic bound for the truncated physical collision potentials -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace GradientSum
open Appendix.Regularized Fisher Fisher.LocalCap Fisher.Clipped
open Higher (basis norm_basis)
open Comparison Comparison.GradientChaos
open Sharp.Sobolev hiding radius_pos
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
variable {G : Velocity → Velocity} {z : ℝ}

def stack (f : Velocity → ℝ) (p ν₀ : ℝ) (X₀ : ℕ → Velocity) (n : ℕ) (v : Velocity) :=
  ∑ i ∈ Finset.range n, dy i^(2*p-2-ν₀)*Interior.cut f (X₀ i) (2*p) (dy i) v

def divergence (f : Velocity → ℝ) (p ν₀ : ℝ) (X₀ : ℕ → Velocity) (n : ℕ) (v : Velocity) :=
  ∑ i ∈ Finset.range n, dy i^(2*p-2-ν₀)*PeakSeries.totalFlux f p (dy i) (X₀ i) v

theorem mean_zero (hf : LogSlice f c C a A L) (hp : 1 < p)
    (ν₀ : ℝ) (X₀ : ℕ → Velocity) (n : ℕ) :
    Expected volume (divergence f p ν₀ X₀ n) 0 := by
  unfold divergence
  have h := Expected.sum (u := fun i v => dy i^(2*p-2-ν₀) *
    PeakSeries.totalFlux f p (dy i) (X₀ i) v) (b := fun _ => 0)
    (Finset.range n) fun i _ => ((PeakSeries.flux_integral hf hp (radius_pos i) (X₀ i)).scale
      (Real.rpow_nonneg (radius_pos i).le (2*p-2-ν₀))).trans (by simp)
  simpa only [Finset.sum_const_zero] using h

theorem one_slice (hf : LogSlice f c C a A L) (hp : 1 < p) (hu : 2*p < 3) (ν₀ : ℝ)
    (x v : Velocity) (i : ℕ) : let z := ‖logGradient f v‖
    3*slack p*(dy i^(2*p-2-ν₀)*Interior.cut f x (2*p) (dy i) v) ≤
      2^p*(dy i^(2*p-2-ν₀)*PeakSeries.totalFlux f p (dy i) x v +
        3*f v*z*ScaleSum.factorAt p ν₀ z i) := by
  intro z
  have he := mul_le_mul_of_nonneg_left (PeakSeries.pointwise hf hp hu x v i)
    (Real.rpow_nonneg (radius_pos i).le (-ν₀))
  rw [sub_eq_add_neg (2*p-2),Real.rpow_add (radius_pos i),← ScaleSum.band_eq]
  unfold z
  linarith only [he]

theorem stack_bound (hf : LogSlice f c C a A L) (hn : 0 < ν₀)
    (hp : 2+ν₀ < 2*p) (hu : 2*p < 3) (X₀ : ℕ → Velocity) (n : ℕ) (v : Velocity) :
    3*slack p*stack f p ν₀ X₀ n v ≤
      2^p*(divergence f p ν₀ X₀ n v + 3*ScaleSum.price p ν₀*ScorePower.target 0 ν₀ f v) := by
  have h := Finset.sum_le_sum (s := Finset.range n) fun i _ =>
    one_slice hf (by linarith : 1 < p) hu ν₀ (X₀ i) v i
  simp only [← Finset.mul_sum,Finset.sum_add_distrib] at h
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity))
  have hv := hf.density.pos v
  refine (mul_le_mul_of_nonneg_left (ScaleSum.sum_band hn hp hu (norm_nonneg (logGradient f v)) n)
    (by positivity : 0 ≤ 3*f v*‖logGradient f v‖)).trans_eq ?_
  rw [Real.rpow_add_of_nonneg (norm_nonneg _) zero_le_one hn.le,Real.rpow_one]
  unfold ScorePower.target ScorePower.magnitude
  ring

end GradientSum
end FengWangKac.Boltzmann.Continuation.Viscosity
