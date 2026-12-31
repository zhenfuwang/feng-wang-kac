import FengWangKac.BoltzmannRestartDeviation

/-! # The empirical criterion from a positive-time one-sided bound -/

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

theorem events (h : P.Limit φ u) (hf : LogSlice f c C a A L)
    (hp : ∀ t ≥ 0, PositiveDensity (u t)) (hs : 0 ≤ s) (ht : s ≤ T)
    (he : Tails (full b γ) u s T size J) (hsz : Tendsto size atTop atTop)
    (hd : EntropyAt (fun n => particles hf P.base.folded P.soft n s) (u s) size)
    (E : ∀ n, Set (Configuration n)) (hm : ∀ n, MeasurableSet (E n))
    (hh : Fast size (fun n => ∫ V in E n, tensorDensity (u T) V)) :
    Tendsto (fun n => ∫ V in E n, particles hf P.base.folded P.soft n T V) atTop (𝓝 0) := by
  let X := fun n => particles hf P.base.folded P.soft n T
  have hi (n) (hn : 2 ≤ n) : Integrable (X n : Configuration n → ℝ) :=
    (LongTime.law hf P.base.folded P.soft hn (hs.trans ht)).integrable
  choose B₀ hB using fun n => event_probe (hm n) (hi n) (hp T (hs.trans ht))
  have hb := restart h hf hp hs ht he hsz hd B₀
    (hh.mono ((eventually_ge_atTop 2).mono fun n hn => ⟨(hB n hn).1,(hB n hn).2.1⟩))
  have hl := hb.sub fraction_limit
  have hu := hb.add fraction_limit
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hz := (hB n hn).2.2
    rw [Real.dist_eq,abs_le] at hz
    unfold X at hz
    linarith only [hz.1]
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hz := (hB n hn).2.2
  rw [Real.dist_eq,abs_le] at hz
  exact sub_le_iff_le_add'.mp hz.2


theorem empirical (h : P.Limit φ u) (hf : LogSlice f c C a A L)
    (hp : ∀ t ≥ 0, PositiveDensity (u t)) (hs : 0 ≤ s) (ht : s ≤ T)
    (he : Tails (full b γ) u s T size J) (hsz : Tendsto size atTop atTop)
    (hsub : Sublinear size)
    (hd : EntropyAt (fun n => particles hf P.base.folded P.soft n s) (u s) size) :
    EmpiricalConvergence (fun n => particles hf P.base.folded P.soft n T) (u T) := by
  intro ψ hm hb ε hε
  exact events h hf hp hs ht he hsz hd
    (fun n => {V : Configuration n | ε ≤ |empiricalAverage ψ V - ∫ v, ψ v * u T v|})
    (fun n => measurableSet_le measurable_const
      (((continuous_empiricalAverage hm).sub continuous_const).abs.measurable))
    (empirical_fast hsub (hp T (hs.trans ht)) hm.measurable hb hε)

end Continuation.Fluctuation.Restart
end FengWangKac.Boltzmann
