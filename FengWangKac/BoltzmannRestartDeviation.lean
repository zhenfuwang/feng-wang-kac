import FengWangKac.Deviation
import FengWangKac.BoltzmannRestartTransfer

/-! # Product large deviations at every intermediate scale -/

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

def Sublinear (size : ℕ → ℕ) : Prop :=
  Tendsto (fun n => (size n : ℝ)/n) atTop (𝓝 0)

theorem exponential (hsz : Sublinear size) (hδ : 0 < δ) :
    Fast size (fun n => 2 * exp (-δ * (n:ℝ))) := by
  intro k _
  have h := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg
      (neg_lt_zero.mpr (half_pos hδ)))
  have hl := (tendsto_exp_atBot.comp h).const_mul 2
  rw [mul_zero] at hl
  have hu := (show Tendsto _ _ _ from hsz).const_mul ((k:ℝ) * log 2)
  rw [mul_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hl
  filter_upwards [hu.eventually (gt_mem_nhds (half_pos hδ)),eventually_gt_atTop 0]
    with n hn hn'
  change 2^(k*size n) * (2 * exp (-δ * (n:ℝ))) ≤ 2 * exp (-(δ/2) * (n:ℝ))
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  have h₂ : exp ((k*size n : ℕ) * log 2) = 2^(k*size n) := by
    rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)]
  rw [← h₂,← exp_add,exp_le_exp]
  rw [← mul_div_assoc] at hn
  have hn₀ := (div_lt_iff₀ (Nat.cast_pos.mpr hn')).mp hn
  push_cast
  linarith only [hn₀]

theorem empirical_fast (hsz : Sublinear size) (hg : PositiveDensity g)
    (hm : Measurable ψ) (hb : ∀ v, |ψ v| ≤ 1) (hε : 0 < ε) :
    Fast size (fun n => ∫ V in {V : Configuration n |
      ε ≤ |empiricalAverage ψ V - ∫ v, ψ v * g v|}, tensorDensity g V) := by
  refine (exponential hsz (deviationRate_pos hε)).mono ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine ⟨integral_nonneg (fun V => (tensorDensity_pos hg.pos V).le),?_⟩
  have hh := deviationEvent_bound (ζ := fun _ : Unit => ψ) hn hε (fun _ => hm) (fun _ => hb)
    (ae_of_all _ fun v => (hg.pos v).le) hg.mass
  simpa [deviationEvent,empiricalAverage] using hh

end Continuation.Fluctuation.Restart
end FengWangKac.Boltzmann
