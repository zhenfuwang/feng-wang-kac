import FengWangKac.BoltzmannPairLimitFull
import FengWangKac.BoltzmannFifthAverage
import FengWangKac.BoltzmannGapIntegral

/-! # A particle collision discrepancy Lipschitz in total variation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Late
open Continuation Continuation.PairLimit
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

def swing (W : Rate) (h : i ≠ j) (F : Configuration n → ℝ) :=
  ∫ x, |(W.particle h).move F x| ∂(W.particle h).law

theorem swing_nn (W : Rate) (h : i ≠ j) (F : Configuration n → ℝ) : 0 ≤ swing W h F :=
  integral_nonneg (fun _ => abs_nonneg _)

theorem frequency_upper {J : Jump (volume : Measure (Configuration n))}
    (hw : J.Bounded K) (hi : Integrable F) (hp : ∀ᵐ V ∂volume, 0 ≤ F V) :
    (∫ V, J.frequency V * F V) ≤ K * ∫ V, F V := by
  rw [← integral_const_mul]
  exact integral_mono_ae (hw.frequency_integrable hi) (hi.const_mul K)
    (hp.mono fun V hV => mul_le_mul_of_nonneg_right (hw.bound V) hV)

theorem swing_le (hw : W.pair.Bounded K) (h : i ≠ j) (hi : Integrable F) :
    swing W h F ≤ 2*K * ∫ V, |F V| := by
  let J := W.particle h
  have hb := Rate.bounded_particle h hw
  have hh := integral_mono (hb.move hi).abs ((hb.target hi.abs).add'' (hb.source hi.abs))
    (fun x => abs_sub (F (J.target x)) (F x.1))
  rw [integral_add (hb.target hi.abs) (hb.source hi.abs),hb.source_integral hi.abs,
    hb.target_integral hi.abs] at hh
  exact hh.trans (by linarith only [frequency_upper hb hi.abs (ae_of_all _ fun _ => abs_nonneg _)])

theorem swing_mass (hw : W.pair.Bounded K) (h : i ≠ j) (hi : Integrable F)
    (hp : ∀ᵐ V ∂volume, 0 ≤ F V) (hm : (∫ V,F V) ≤ 1) :
    swing W h F ≤ 2*K := by
  refine (swing_le hw h hi).trans ?_
  rw [integral_congr_ae (hp.mono fun V hV => abs_of_nonneg hV)]
  exact mul_le_of_le_one_right (mul_nonneg zero_le_two hw.nonneg) hm

theorem swing_lip (hw : W.pair.Bounded K) (h : i ≠ j)
    (hi : Integrable F) (hj : Integrable G) :
    |swing W h F - swing W h G| ≤ 2*K * ∫ V, |F V - G V| := by
  have hb := Rate.bounded_particle h hw
  refine le_trans ?_ (swing_le hw h (hi.sub hj))
  unfold swing
  rw [← integral_sub (hb.move hi).abs (hb.move hj).abs]
  refine abs_integral_le_integral_abs.trans (integral_mono
    ((hb.move hi).abs.sub (hb.move hj).abs).abs (hb.move (hi.sub hj)).abs fun x => ?_)
  simp only [Jump.move]
  refine (abs_abs_sub_abs_le _ _).trans_eq ?_
  congr 1
  ring

theorem swing_limit {l : Filter ι} {Y : ι → Configuration n → ℝ}
    (hw : W.pair.Bounded K) (h : i ≠ j) (hi : Integrable F)
    (hj : ∀ᶠ r in l, Integrable (Y r)) (hl : Tendsto (fun r => ∫ V, |Y r V - F V|) l (𝓝 0)) :
    Tendsto (fun r => swing W h (Y r)) l (𝓝 (swing W h F)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (by simpa using hl.const_mul (2*K) : Tendsto (fun r => 2*K * ∫ V, |Y r V - F V|) l (𝓝 0))
  filter_upwards [hj] with r hr
  rw [Real.dist_eq]
  exact swing_lip hw h hr hi

end Late
end FengWangKac.Boltzmann
