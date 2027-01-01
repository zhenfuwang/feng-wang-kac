import FengWangKac.BoltzmannCubicChargeProduction

/-! # Passage to smooth logarithmic slices with the actual cubic integral -/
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
namespace CubicCharge
variable {γ₀ : ℝ}

theorem third_limit (hs : ∀ n, LogSlice (seq n) c C a A L)
    (ht : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v))) :
    Tendsto (fun n => ∫ v, seq n v ^ 3) atTop (𝓝 (∫ v, f v ^ 3)) := by
  have hi : Integrable (bell C a) := by
    simpa only [Continuation.power,mul_zero,pow_zero,one_mul] using
      Continuation.power_bell 0 (hs 0).bounds.decay C
  refine tendsto_integral_of_dominated_convergence _
    (fun n => ((hs n).continuous.pow 3).aestronglyMeasurable)
    (hi.const_mul (C^2)) (fun n => ae_of_all _ fun v => ?_)
    (ae_of_all _ fun v => (ht v).pow 3)
  have hf := hs n
  have hp := (hf.density.pos v).le
  have hb := hf.bounds.upper v
  have hC := hb.trans (bell_cap hf.bounds.upper_pos.le hf.bounds.decay.le v)
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hp _),pow_succ]
  exact mul_le_mul (pow_le_pow_left₀ hp hC 2) hb hp (sq_nonneg _)

theorem expense_limit (hs : ∀ n, LogSlice (seq n) c C a A L)
    (ht : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v))) (b : Angular) (γ : ℝ) :
    Tendsto (fun n => expense j₀ b γ (seq n)) atTop (𝓝 (expense j₀ b γ f)) := by
  have hp := (moment_limit j₀ hs ht).add ((third_limit hs ht).const_add
    ((∫ z, localPower (reduced γ) z) + 1))
  exact ((hp.const_mul _).mul (info_limit j₀ hs ht)).const_mul _

theorem tangent (hf : LogSlice f c C a A L)
    (hg : LogSlice g c C a A L) (h₁ : ContDiff ℝ 2 f) (h₂ : ContDiff ℝ 2 g)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) (hν : ν₀ < 1)
    (hgap : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) (hr : 0 ≤ r) :
    r * ((info j₀) f - (info j₀) g) + diss j₀ b γ f / 4 ≤
      expense j₀ b γ f + (scale j₀) L * (residual j₀) b γ f g r := by
  have h := to_datum hf h₁
  have ht := (residual_test j₀) hf hg hb.folded hγ ((test_bound j₀) h) r
  rw [(contact j₀) h] at ht
  have hs := mul_le_mul_of_nonneg_left (sub_le_sub_left ((support j₀) h (to_datum hg h₂)) ((info j₀) f)) hr
  linarith only [ht,hs,production j₀ hγ hb hν hgap hd h]

theorem inequality (hf : LogSlice f c C a A L)
    (hg : LogSlice g c C a A L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hν : ν₀ < 1)
    (hgap : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) (hr : 0 ≤ r) :
    r * ((info j₀) f - (info j₀) g) + diss j₀ b γ f / 4 ≤
      expense j₀ b γ f + (scale j₀) (4*L) * (residual j₀) b γ f g r := by
  obtain ⟨F,hF,h₁,hf'⟩ := approximation hf
  obtain ⟨G,hG,h₂,hg'⟩ := approximation hg
  have hi := ((info_limit j₀) hF hf').sub ((info_limit j₀) hG hg')
  have he := (residual_limit j₀) hF hG hf' hg' hb.folded hγ r
  exact le_of_tendsto_of_tendsto' ((hi.const_mul r).add
    ((diss_limit j₀ hb.folded hγ hF hf').div_const 4))
    (((expense_limit j₀) hF hf' b γ).add (he.const_mul _))
    (fun n => tangent j₀ (hF n) (hG n) (h₁ n) (h₂ n) hb hγ hν hgap hd hr)

end CubicCharge
end Retained
end PowerWeight
end Fisher
end FengWangKac.Boltzmann
