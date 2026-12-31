import FengWangKac.BoltzmannPairLimitLaw

/-! # Extracting one-particle observables from the unordered pair statistic -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Terminal Appendix
variable {W' : Rate} {z : Event} {H H' : Event → ℝ} {J J' : Pair → ℝ}

def sumTest (g : Velocity → ℝ) (p : Pair) := g p.1 + g p.2

theorem Test.sumTest (h : Test g M) : Test (PairLimit.sumTest g) (M+M) :=
  ⟨(h.measurable.comp measurable_fst).add (h.measurable.comp measurable_snd),
    add_nonneg h.nonneg h.nonneg,fun _ => (abs_add_le _ _).trans (add_le_add (h.bound _) (h.bound _))⟩

theorem statistic_sum (hn : 2 ≤ n) (g : Velocity → ℝ) :
    (statistic (sumTest g) : Configuration n → ℝ) = sampleMean g := by
  have hh : (2:ℝ) ≤ n := by exact_mod_cast hn
  funext V
  simp only [statistic,pairAverage,sumTest,extract,sampleMean,sampleSum]
  rw [pair_projection (fun i => g (V i)),inv_mul_cancel_left₀ (by linarith : (n:ℝ)-1 ≠ 0)]

theorem integral_sum (hf : PositiveDensity f) (hg : Test g M) :
    (1/2:ℝ) * (∫ p, product f f p * sumTest g p) = ∫ v, f v * g v := by
  let h := fun v => f v * g v
  have hi : Integrable h := hg.int hf.integrable
  have he (p : Pair) : product f f p * sumTest g p = h p.1 * f p.2 + f p.1 * h p.2 := by
    unfold h product sumTest
    ring
  simp_rw [he]
  rw [Measure.volume_eq_prod,integral_add (hi.mul_prod hf.integrable) (hf.integrable.mul_prod hi),
    integral_prod_mul h f,integral_prod_mul f h,hf.mass]
  unfold h
  ring

theorem PairConvergence.sample (hp : PairConvergence Z u s) (hf : PositiveDensity (u s))
    (hg : Test g M) :
    Tendsto (fun n => expectation (Z n s) (sampleMean g)) atTop (𝓝 (∫ v, u s v * g v)) := by
  rw [← integral_sum hf hg]
  refine (hp _ _ hg.sumTest).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [mean,statistic_sum hn]
  rfl

theorem PairConvergence.congr (hp : PairConvergence Z u s) (he : u s =ᵐ[volume] q s) :
    PairConvergence Z q s := by
  intro J M hJ
  have hx : product (u s) (u s) =ᵐ[volume] product (q s) (q s) := by
    rw [Measure.volume_eq_prod]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
      Measure.quasiMeasurePreserving_snd.ae he] with p h₁ h₂
    exact congrArg₂ (· * ·) h₁ h₂
  have hi : (∫ p, product (u s) (u s) p * J p) = (∫ p, product (q s) (q s) p * J p) :=
    integral_congr_ae (hx.mono fun p h => congrArg (· * J p) h)
  rw [← hi]
  exact hp _ _ hJ

theorem PairLimitAE.version (hP : P.Limit φ u) (hp : PairLimitAE Z u) :
    PairLimitAE Z (Smoothing.version P φ) := by
  filter_upwards [hp,ae_restrict_mem measurableSet_Ioi] with t ht hs
  exact ht.congr (version_eq hP (le_of_lt hs)).symm

end Continuation.PairLimit
end FengWangKac.Boltzmann
