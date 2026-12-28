import FengWangKac.BoltzmannLongInformation
import FengWangKac.BoltzmannPacketSoftTest

/-! # A Gaussian envelope for the full collision operator and all its cutoffs -/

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

def fluxConstant (L C a : ℝ) (b : Angular) :=
  collisionScale L C a * b.betaTwo * fluxEnvelopeMass (a/2/2)

theorem flux_majorant (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hw : ∀ z, W z ≤ full b γ z) (v : Velocity) :
    ‖angularProjection W f v * f v‖ ≤ bell (fluxConstant L C a b) (a/2/2) v := by
  have ha := half_pos hf.bounds.decay
  have hx := collisionScale_nonneg hf.logControl.nonneg hf.bounds.decay C
  have he := weightedRadial_mean (half_pos ha) hγ v
  let D := collisionScale L C a * b.betaTwo * exp (-(a/2/2)*‖v‖^2)
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg hx b.second_pos.le) (exp_pos _).le
  have hi := he.scale hD
  rw [← densityProjection_eq]
  refine (norm_integral_le_of_norm_le hi.integrable ?_).trans (hi.le.trans_eq ?_)
  · filter_upwards with w
    rw [Real.norm_eq_abs]
    refine (hf.density_abs hb hw (v,w)).trans ?_
    have hh : pairBell (a/2) (v,w) ≤ exp (-(a/2/2)*‖v‖^2) * pairBell (a/2/2) (v,w) := by
      rw [pairBell,pairBell,← exp_add,exp_le_exp,energy]
      dsimp
      linarith only [mul_nonneg ha.le (sq_nonneg ‖w‖)]
    have hs := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hx) b.second_pos.le)
      (radialFactor_nonneg γ (norm_nonneg (v-w)))
    unfold D weightedRadial speed relative
    dsimp
    linarith only [hs]
  unfold D bell fluxConstant
  ring

theorem soft_majorant (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (v : Velocity) :
    ‖softQ b γ f v‖ ≤ bell (fluxConstant L C a b) (a/2/2) v :=
  flux_majorant hf hb hγ (fun _ => le_rfl) v

theorem cut_majorant (hf : LogSlice f c C a A L) (he : GoodCut b ε) (hγ : VerySoft γ)
    (v : Velocity) :
    ‖Q (cutoff b γ ε) f f v‖ ≤ bell (fluxConstant L C a b) (a/2/2) v := by
  have hw := he.part hγ
  rw [← projection_product hf.density,← angularProjection_eq hf.density hf.continuous
    hw.axial hw.bounded]
  exact flux_majorant hf he.folded hγ hw.dominated v

end LongTime

end FengWangKac.Boltzmann
