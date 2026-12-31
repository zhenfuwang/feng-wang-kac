import FengWangKac.BoltzmannWFIUniform

/-! # An explicit kernel constant for fourth-order Fisher production -/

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
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
namespace VelocityWeight
open Weighted Approximation

def price (b : Angular) (γ : ℝ) :=
  81/2*(36*(b.betaTwo/4 + angleMoment b 1)*radialPrice γ)

theorem price_pos (b : Angular) (γ : ℝ) : 0 < price b γ := by
  have := b.second_pos
  have := angleMoment_nonneg b 1
  have := radialPrice_pos γ
  unfold price
  positivity

theorem explicit_errors (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) :
    let K := 36*(b.betaTwo/4 + angleMoment b 1)*radialPrice γ
    ∀ ⦃C a L : ℝ⦄ ⦃f : Velocity → ℝ⦄, Datum f C a L →
      (∫ x, mismatchCost f errorWeight x ∂(full b γ).law) ≤ charge K 3 f ∧
      (∫ x, baseError f x ∂(full b γ).law) ≤ charge K 3 f := by
  let J := b.betaTwo/4 + angleMoment b 1
  have hp : 0 < b.betaTwo / 4 := div_pos b.second_pos (by norm_num)
  have ha := angleMoment_nonneg b 1
  have hj : 0 < J := add_pos_of_pos_of_nonneg hp ha
  intro K C a L f hf
  have hm := single_charge hf hγ hj.le
  have hi : 0 ≤ ∫ p, Weighted.weightedCost f major γ p := integral_nonneg (weightedCost_nonneg hf major_nonneg γ)
  obtain ⟨h₁,h₂⟩ := major_mismatch hf hγ b
  constructor
  · exact (integral_mono (mismatch_int hf hγ b) h₁ (mismatch_le_major hf)).trans
      (h₂.trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ha) hi).trans hm))
  exact (baseError_major hf hγ hb hν).2.trans
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hp.le) hi).trans hm)

theorem work (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) :
    WorkBound b γ ν₀ (price b γ) 3 := by
  let K := 36*(b.betaTwo/4 + angleMoment b 1)*radialPrice γ
  change WorkBound b γ ν₀ (81/2*K) 3
  have hm := explicit_errors hγ hb hν
  intro C a L f hf hp ε hε
  obtain ⟨hi,hb'⟩ := common_balance hf hb.folded hγ hg hd
  obtain ⟨h₁,h₂⟩ := hm hf
  have hx := mismatch_int hf hγ b
  have hy := baseError_int hf hγ hb hν
  have he := fun n => (stepSize_range zero_lt_one n).1
  have hr := tilt_limit b (π/2) γ hp he (stepSize_limit 1)
  have ht := law_limit (P := fun x => common (before x) * balance γ f x) hr ((shell_common_measurable.comp measurable_fst).mul
    ((measurable_remainder hf γ).sub (measurable_dissipation hf))) hi
  filter_upwards [ht.eventually (ge_mem_nhds (lt_of_le_of_lt hb' hε))] with n hn
  have hle := law_mono (hr.below n)
  have hc := weighted_variation_int hf (hb.tilted_cutoff (he n)) hγ
  have hj := integrate hf.density hγ hc (hi.mono_measure hle)
    (hx.mono_measure hle) (hy.mono_measure hle)
  have hm₁ := (integral_mono_measure hle (ae_of_all _ (mismatchCost_nonneg hf errorWeight_nonneg))
    hx).trans h₁
  have hm₂ := (integral_mono_measure hle (ae_of_all _ (baseError_nonneg hf.density)) hy).trans h₂
  have ha : charge (81/2*K) 3 f = 81/2 * charge K 3 f := by unfold charge; ring
  rw [ha]
  linarith only [hj,hm₁,hm₂,hn,hε]

end VelocityWeight
end Fisher
end FengWangKac.Boltzmann
