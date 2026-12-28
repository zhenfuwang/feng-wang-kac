import FengWangKac.BoltzmannRelaxationEntropy

/-! # Selecting a time with small dissipation and a bounded third moment -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Relaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix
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
variable {x₀ y₀ x₁ y₁ x₂ y₂ X₀ Y₀ G₁ K₂ a₀ b₀ d₀' δ₀ : ℝ} {i₁ j₁ : ℕ}
variable {seq : ℕ → Velocity → ℝ} {times : ℕ → ℝ}

theorem slope (hs : 0 < s) (hδ : 0 < δ) (hl : ∀ t ≥ s, K ≤ H t)
    (hd : ∀ t > 0, HasDerivAt H (J t) t) :
    ∃ t > s, -δ ≤ J t := by
  let r := (H s - K + 1) / δ
  have hr : 0 < r := div_pos (by linarith only [hl s le_rfl]) hδ
  have he := lt_add_of_pos_right s hr
  have hc : ContinuousOn H (Icc s (s+r)) :=
    fun _ ht => (hd _ (hs.trans_le ht.1)).continuousAt.continuousWithinAt
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope H J he hc
    (fun x hx => hd x (hs.trans hx.1))
  refine ⟨t,ht.1,?_⟩
  rw [ht',add_sub_cancel_left]
  apply (le_div_iff₀ hr).mpr
  have hh : δ * r = H s - K + 1 := mul_div_cancel₀ _ hδ.ne'
  linarith only [hl (s+r) he.le,hh]

theorem selection (hu : Regular b γ u) (hb : PowerAngles b β ν₀ θ l D)
    (hγ : VerySoft γ) (hε : 0 < ε) (hs : 1 ≤ s)
    (hp : ∀ t ≥ 1, (∫ v, sixth v * softQ b γ (u t) v) ≤
      (3/4 * b.betaTwo) * (K - moment 3 (u t))) :
    ∃ t > s, moment 3 (u t) ≤ K+1 ∧
      dissipationRate b γ (u t) ≤ ε*(3/4 * b.betaTwo)*(K+1) := by
  have hs' := zero_lt_one.trans_le hs
  have hk := b.second_pos
  have hc : 0 < ε * (3/4 * b.betaTwo) := by positivity
  obtain ⟨t,ht,he⟩ := slope hs' hc
    (fun _ h => lower hu hb hγ hε.le (hs'.le.trans h)) (fun _ => differentiable hu hb.folded hγ ε)
  have ht' := (hs'.trans ht).le
  have hf := hu.density ht'
  have hm := mul_le_mul_of_nonneg_left (hp t (hs.trans ht.le)) hε.le
  unfold derivative at he
  refine ⟨t,ht,(mul_le_mul_iff_right₀ hc).mp ?_,?_⟩
  · linarith only [he,hm,rate_nonneg hf b γ]
  linarith only [he,hm,mul_nonneg hc.le (moment_nonneg hf 3)]

end Relaxation

end FengWangKac.Boltzmann
