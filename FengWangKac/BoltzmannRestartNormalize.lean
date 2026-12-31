import FengWangKac.BoltzmannRestartSmall
import FengWangKac.BoltzmannProductStatistic

/-! # Scaling the probability estimate to the collision kernel -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Restart
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix
open Sharp.Rosenthal
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}

def unitKernel (W : Rate) (g : Velocity → ℝ) (R : ℝ) : Pair → ℝ :=
  fun p => R⁻¹ * centered W g p

def tailAt (W : Rate) (g : Velocity → ℝ) (R : ℝ) (n : ℕ) :=
  Sample.pairTail (velocityLaw g) n (unitKernel W g R)

theorem unit_second (hg : PositiveDensity g) (hr : 0 < R) (he : SquareAt W g R) :
    Expected ((hg.law : Measure Velocity).prod (hg.law : Measure Velocity))
      (fun p => unitKernel W g R p ^ 2) 1 := by
  have h := (show Expected _ _ _ from he).scale (sq_nonneg R⁻¹)
  simp only [inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 hr.ne')] at h
  simpa only [unitKernel,mul_pow,inv_pow] using h

theorem spill_le (hg : PositiveDensity g) (hc : Centered (hg.law : Measure Velocity)
      (centered W g)) (hn : 2 ≤ n) (hr : 0 < R) (he : SquareAt W g R)
    (hu : tailAt W g R n ≤ A) (hs : 0 ≤ s) :
    spill W n g (R * (512*s)) ≤ R * (Sample.signCost s + 16 * Sample.cost n A) := by
  have hh := Sample.bound (scaled_center hc R⁻¹) hn (unit_second hg hr he) hu hs
  have hm : Measurable (fun V : Configuration n => max (stat n (centered W g) V - R*(512*s)) 0) :=
    (hc.stat_meas.sub_const _).max measurable_const
  have ht := (hh.scale hr.le).mono hm (fun _ => le_max_right _ _) (fun V => by
    rw [mul_max_of_nonneg _ _ hr.le,mul_sub,mul_zero,scaled_stat hr]
    exact max_le_max (sub_le_sub (le_abs_self _) le_rfl) le_rfl)
  unfold spill spike
  have hx := ht.le
  rw [tensor_law hg] at hx
  exact hx

theorem price_meas (W : Rate) (hu : Measurable (Function.uncurry u)) (s : ℝ)
    (hJ : Measurable J) (m n : ℕ) :
    Measurable (price W u s J m n) := by
  let q := fun t => u (t+s)
  have hq : Measurable (Function.uncurry q) :=
    hu.comp ((measurable_fst.add_const s).prodMk measurable_snd)
  have hk : Measurable (fun t => (m:ℝ) * J t) := measurable_const.mul hJ
  have hi := ((((stat_joint W hq n).sub (hk.comp measurable_fst)).max
    (measurable_const (a := (0:ℝ)))).mul (tensor_joint hq n))
  exact (hi.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.max measurable_const

end Continuation.Fluctuation.Restart
end FengWangKac.Boltzmann
