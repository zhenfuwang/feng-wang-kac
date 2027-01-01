import FengWangKac.BoltzmannWeightedDissIntegral
import FengWangKac.BoltzmannPowerWeightWork

/-! # Weighted Fisher production for the non-cutoff operator -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
namespace PowerWeight
open Approximation
variable {seq seq' : ℕ → Velocity → ℝ}
variable {m : ℕ}
variable (j₀ : ℕ)
namespace Retained
open Weighted

theorem production (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) :
    ∀ ⦃C a L : ℝ⦄ ⦃f : Velocity → ℝ⦄, Datum f C a L →
      (∫ v, test j₀ f v * softQ b γ f v) + diss j₀ b γ f / 4 ≤
        charge j₀ (2*PowerWeight.price j₀ b γ) 3 f := by
  let J := b.betaTwo/4 + angleMoment b 1
  let K := (2*factor j₀)*J*radialPrice γ
  have hp := div_pos b.second_pos (show 0 < (4:ℝ) by norm_num)
  have ha := angleMoment_nonneg b 1
  have hj : 0 < J := add_pos_of_pos_of_nonneg hp ha
  change ∀ ⦃C a L : ℝ⦄ ⦃f : Velocity → ℝ⦄, Datum f C a L →
      (∫ v, test j₀ f v * softQ b γ f v) + diss j₀ b γ f / 4 ≤
        charge j₀ (2*(81/2*K)) 3 f
  intro C a L f hf
  have h₀ := hb.exponent.1
  obtain ⟨hi,hb'⟩ := floor_balance j₀ hf hb.folded hγ hg hd
  obtain ⟨hx,h₁⟩ := mismatch_bound j₀ hf hγ b
  obtain ⟨hy,h₂⟩ := baseError_major j₀ hf hγ hb hν
  have hv := single_charge j₀ hf hγ hj.le
  have hz : 0 ≤ ∫ p, Weighted.weightedCost f (penalty j₀) γ p :=
    integral_nonneg (weightedCost_nonneg hf (penalty_nonneg j₀) γ)
  have he := fun n => (stepSize_range zero_lt_one n).1
  have hr := tilt_limit b (π/2) γ h₀ he (stepSize_limit 1)
  have ht := law_limit (P := fun x => floorWeight j₀ (before x) * balance γ f x) hr
    (((shell_floor_measurable j₀).comp measurable_fst).mul
      ((measurable_remainder hf γ).sub (measurable_dissipation hf))) hi
  have hd' := law_limit hr (measurable_cost j₀ hf.slice) (cost_integrable j₀ hf.slice hb.folded hγ)
  have hf' := fun n => hb.tilted_cutoff (he n)
  have hsv := test_limit j₀ hr (test_bound j₀ hf) hf.slice hb.folded hf' hγ
  have heq : charge j₀ (2*(81/2*K)) 3 f = 81 * charge j₀ K 3 f := by unfold charge; ring
  rw [heq]
  have hv' : 0 ≤ charge j₀ K 3 f := (mul_nonneg hj.le hz).trans hv
  have hfin := (hsv.add (hd'.div_const 4)).sub (ht.div_const 2)
  refine le_trans ?_ (le_of_tendsto hfin ?_)
  · unfold diss
    linarith only [hb']
  filter_upwards with n
  rw [test_cutoff j₀ hf (tilt_folded hb.folded hb.exponent.1 (he n) _) (hf' n) hγ]
  have hle := law_mono (hr.below n)
  have hc := weighted_variation_int j₀ hf (hb.tilted_cutoff (he n)) hγ
  have hq := integrate j₀ hf.density hγ hc (hi.mono_measure hle)
    (hx.mono_measure hle) (hy.mono_measure hle)
    ((cost_integrable j₀ hf.slice hb.folded hγ).mono_measure hle)
  have hm₁ := (((integral_mono_measure hle (ae_of_all _
    (mismatchCost_nonneg hf (penalty_nonneg j₀))) hx).trans h₁).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ha) hz)).trans hv
  have hm₂ := (((integral_mono_measure hle (ae_of_all _
    (baseError_nonneg j₀ hf.density)) hy).trans h₂).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hp.le) hz)).trans hv
  linarith only [hq,hm₁,hm₂,hv']

end Retained
end PowerWeight
end Fisher
end FengWangKac.Boltzmann
