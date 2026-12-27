import FengWangKac.BoltzmannTiltGibbs
import FengWangKac.BoltzmannLogControl

/-! # Controlling an invariant pair tail by the empirical high-energy sum -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt
open Uniformization
variable {W W' W₀ : Rate} {γ ν₀ L₀ L₁ L₂ R₀ C₀ A₀ T₀ : ℝ} {β : ℝ → ℝ}
variable {V : Configuration n} {S : Set (Configuration n)}
variable {p₀ : Pair} {σ ω : Direction} {x₀ : State n}

def pairTail (R : ℝ) (p : Pair) := if R^2 < energy p then pairSize p else 0

def tailError (R B ε : ℝ) (p : Pair) := ε + B * pairTail R p

theorem pairTail_meas (R : ℝ) : Measurable (pairTail R) := by
  have hm : Measurable (energy : Pair → ℝ) := by unfold energy; fun_prop
  exact Measurable.ite (measurableSet_lt measurable_const hm) (measurable_const.add hm)
    measurable_const

theorem pairTail_nonneg (R : ℝ) (p : Pair) : 0 ≤ pairTail R p := by
  rw [pairTail]
  split
  · exact (pairSize_pos _).le
  exact le_rfl

theorem tailError_invariant (R B ε : ℝ) (p : Pair) (σ : Direction) :
    tailError R B ε (outgoing p σ) = tailError R B ε p := by
  simp [tailError,pairTail]

theorem pairTail_le (R : ℝ) (p : Pair) :
    pairTail R p ≤ 2 * (above (R^2/2) p.1 + above (R^2/2) p.2) := by
  have ht : pairSize p ≤ linearEnergy p.1 + linearEnergy p.2 := by
    unfold pairSize linearEnergy energy
    linarith
  have hs := above_nonneg (R^2/2) p.1
  have hu := above_nonneg (R^2/2) p.2
  rw [pairTail]
  split
  · next he =>
      have hk : R^2 < pairSize p := by rw [pairSize]; linarith
      rcases le_total (linearEnergy p.1) (linearEnergy p.2) with h|h
      · rw [show above (R^2/2) p.2 = linearEnergy p.2 from if_pos
          (by linarith only [ht,hk,h] : R^2/2 ≤ linearEnergy p.2)]
        linarith only [ht,h,hs]
      rw [show above (R^2/2) p.1 = linearEnergy p.1 from if_pos
          (by linarith only [ht,hk,h] : R^2/2 ≤ linearEnergy p.1)]
      linarith only [ht,h,hu]
  positivity

theorem pairTail_average (hn : 2 ≤ n) (R : ℝ) (X : Configuration n) :
    pairAverage (pairTail R) X ≤ 2 * sampleSum (above (R^2/2)) X := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (n:ℝ)-1 ≠ 0 := by linarith
  let b := fun i => above (R^2/2) (X i)
  have he : pairs (fun i j => pairTail R (extract i j X)) ≤
      pairs (fun i j => 2*(b i+b j)) := pairs_mono fun i j _ => pairTail_le R (X i,X j)
  refine (mul_le_mul_of_nonneg_left he (partner_nonneg hn)).trans_eq ?_
  rw [← pairs_mul,pair_projection,mul_left_comm,inv_mul_cancel_left₀ hp]
  rfl

theorem tail_integrable (hF : EntropyPair F (tensorDensity f))
    (hg : TwoGaussians f c C a A) (hf : PositiveDensity f) (R : ℝ) (i j : Fin n) :
    Integrable (fun X => F X * pairTail R (extract i j X)) := by
  have hi := (above_budget hf hg hF (R^2/2)).1
  have hm := (pairTail_meas R).comp (continuous_extract i j).measurable
  refine (hi.const_mul 4).mono'
    (hF.integrable_left.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
  filter_upwards [hF.nonneg] with X hx
  rw [Real.norm_of_nonneg (mul_nonneg hx (pairTail_nonneg _ _))]
  have h₁ (k : Fin n) : above (R^2/2) (X k) ≤ sampleSum (above (R^2/2)) X :=
    single_le_sum (f := fun l => above (R^2/2) (X l)) (fun _ _ => above_nonneg _ _)
      (Finset.mem_univ k)
  have he := pairTail_le R (X i,X j)
  change F X * pairTail R (X i,X j) ≤ _
  dsimp only at he
  linarith only [mul_le_mul_of_nonneg_left he hx,mul_le_mul_of_nonneg_left (h₁ i) hx,
    mul_le_mul_of_nonneg_left (h₁ j) hx]

end Tilt

end Matching

end FengWangKac.Boltzmann
