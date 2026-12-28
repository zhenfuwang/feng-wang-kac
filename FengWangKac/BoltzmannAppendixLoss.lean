import FengWangKac.BoltzmannAppendixRecoil

/-! # A cutoff-independent lower bound for the bilinear collision operator -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}

open Decay

theorem drift_lower (hf : Second 8 f L) (hn : ∀ v, 0 ≤ f v) (hg : Input g B)
    (hγ : VerySoft γ) (hs : FoldAngle s) (ε : ℝ) (v : Velocity) :
    -(4*L*tail 8 v*potential γ g v) * sin s^2 ≤ drift γ f g ε v s := by
  have hi := input_of_second hf hn
  have hu : Integrable (movedGain f g ε v s) (spinLaw γ) :=
    masked_int (moved_int hi hg hγ v s) ε s
  obtain ⟨hj,he⟩ := reflected_gain hi hg hγ s ε v
  have hk := (hg.moment hγ v).integrable.const_mul (8*L*tail 8 v*sin s^2)
  have ht := (loss_int hg hγ f ε v s).const_mul 2
  have hp := integral_mono ht ((hu.add'' hj).add'' hk) (recoil_cost hf hn hg hs ε v)
  rw [integral_const_mul,integral_add (hu.add'' hj) hk,integral_add hu hj,he,
    integral_const_mul] at hp
  rw [drift_eq hi hg hγ hs,potential]
  linarith only [hp,gain_lower hi hg hγ hs ε v]

theorem cutoff_lower (hf : Second 8 f L) (hn : ∀ v, 0 ≤ f v) (hg : Input g B)
    (hγ : VerySoft γ) (he : GoodCut b ε) :
    ∀ᵐ v ∂volume, -(4*L*b.betaTwo)*(tail 8 v*potential γ g v) ≤ Q (cutoff b γ ε) f g v := by
  have hi := input_of_second hf hn
  filter_upwards [cut_drift hi.continuous hg.continuous hi.integrable hg.integrable he hγ]
    with v hv
  have ha := angleMeasure_expected b
  have hp := ha.integrable.const_mul (-(4*L*tail 8 v*potential γ g v))
  have hl := integral_mono_ae hp hv.1 ((angleMeasure_range he.folded).mono
    (fun s hs => drift_lower hf hn hg hγ hs ε v))
  rw [integral_const_mul,hv.2] at hl
  refine le_trans ?_ hl
  have hs := mul_le_mul_of_nonneg_left ha.le (mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hf.nonneg) (tail_pos 8 v).le)
    (hg.potential_pos γ v))
  linarith only [hs]

def mixedPrice (b : Angular) (γ L : ℝ) := 8*L*b.betaTwo*weightPrice γ

theorem mixedPrice_nonneg (b : Angular) (γ : ℝ) (hl : 0 ≤ L) :
    0 ≤ mixedPrice b γ L :=
  mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hl) b.second_pos.le) (weightPrice_nonneg _)

theorem cutoff_absolute (hf : Second 8 f L) (hn : ∀ v, 0 ≤ f v) (hg : Input g B)
    (hγ : VerySoft γ) (he : GoodCut b ε) :
    (∫ v, |Q (cutoff b γ ε) f g v|) ≤ mixedPrice b γ L * ∫ v, g v := by
  have hw := cutoff_frequency he.folded hγ.nonpos he.range.1 he.range.2
  have hi := hf.integrable (by decide)
  have hj := Q_integrable hw hi hg.integrable
  have hp := hg.weighted hγ
  have hk := hp.integrable.const_mul (8*L*b.betaTwo)
  refine (integral_mono_ae hj.abs (hj.add'' hk) ?_).trans ?_
  · filter_upwards [cutoff_lower hf hn hg hγ he] with v hv
    have ht := mul_nonneg (tail_pos 8 v).le (hg.potential_pos γ v)
    have hl := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8)
      hf.nonneg) b.second_pos.le) ht
    exact abs_le.mpr ⟨by linarith only [hv],le_add_of_nonneg_right hl⟩
  rw [integral_add hj hk,Q_mass hw hi hg.integrable,zero_add,integral_const_mul,mixedPrice]
  exact (mul_le_mul_of_nonneg_left hp.le
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hf.nonneg) b.second_pos.le)).trans_eq (by ring)

end Appendix

end FengWangKac.Boltzmann
