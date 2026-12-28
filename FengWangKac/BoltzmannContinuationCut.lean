import FengWangKac.BoltzmannContinuationAngular
import FengWangKac.BoltzmannContinuationWeak

/-! # The reflected moment inequality on each retained set of collisions -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}

def priced (n : ℕ) (W : Rate) (f : Velocity → ℝ) (x : Event) :=
  W x * (product f f (before x) * collisionChange (power (n+2)) x)

theorem reflected_rate (n : ℕ) (ha : Axial W) (f : Velocity → ℝ) (p : Pair) (σ : Direction) :
    priced n W f (p,σ) + priced n W f (p,mirror (incoming p) σ) =
      product f f p * (W (p,σ) * mirrorSum (pairSum (power (n+2))) p σ) := by
  rw [priced,priced,ha]
  simp only [collisionChange,mirrorSum,pairSum,before,after]
  ring

theorem rate_integral (n : ℕ) (hf : LogSlice f c C a A L) (he : GoodCut b ε) (hγ : VerySoft γ) :
    Integrable (priced n (cutoff b γ ε) f) events ∧
    (∫ v, power (n+2) v * Q (cutoff b γ ε) f f v) =
      (1/2:ℝ) * ∫ x, priced n (cutoff b γ ε) f x ∂events := by
  obtain ⟨hi,hh⟩ := power_weak (by omega : 0 < n+2) hf he hγ
  exact ⟨(cutoff b γ ε).pair.law_integrable.mp hi,
    hh.trans (congrArg ((1/2:ℝ) * ·) ((cutoff b γ ε).pair.law_integral _))⟩

theorem portion_bound (hγ : VerySoft γ) (hf : PositiveDensity f) (he : GoodCut b ε)
    (n : ℕ) (p : Pair) (σ : Direction) :
    priced n (cutoff b γ ε) f (p,σ) + priced n (cutoff b γ ε) f (p,mirror (incoming p) σ) ≤
      (portion b γ ε).indicator (major b γ n f) (p,σ) := by
  rw [reflected_rate n (he.part hγ).axial]
  have hr := portion_rate he γ (fun x => mirrorSum (pairSum (power (n+2))) x.1 x.2) (p,σ)
  dsimp only at hr
  rw [← hr]
  by_cases hx : (p,σ) ∈ portion b γ ε
  · rw [indicator_of_mem hx,indicator_of_mem hx]
    exact pair_estimate hγ hf b n p σ
  rw [indicator_of_notMem hx,indicator_of_notMem hx,mul_zero,mul_zero]

theorem cut_integral (hf : LogSlice f c C a A L) (hγ : VerySoft γ) (he : GoodCut b ε)
    (hi : Integrable (major b γ n f) events) :
    4 * (∫ v, power (n+2) v * Q (cutoff b γ ε) f f v) ≤
      ∫ x in portion b γ ε, major b γ n f x ∂events := by
  obtain ⟨hj,hq⟩ := rate_integral n hf he hγ
  have hm := (Relaxation.cover he.folded γ).measurableSet ε
  rw [← integral_indicator hm,hq,← mul_assoc,show (4:ℝ)*(1/2) = 2 by norm_num]
  exact reflection hj (hi.indicator hm) (portion_bound hγ hf.density he n)

end Continuation

end FengWangKac.Boltzmann
