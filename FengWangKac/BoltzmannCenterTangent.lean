import FengWangKac.BoltzmannCenterProduction
import FengWangKac.BoltzmannCenterLimit

/-! # A lower bound on the Fisher drop for two logarithmic slices -/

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
namespace Center

open Approximation

theorem tangent (hf : LogSlice f c C a A L) (hg : LogSlice g c C a A L)
    (h₁ : ContDiff ℝ 2 f) (h₂ : ContDiff ℝ 2 g)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hs : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) (hr : 0 ≤ r) :
    r * (information f - information g) + diss b γ f / 2 ≤ (L^2+6*L) * defect b γ f g r := by
  have h := to_datum hf h₁
  have ht := residual_test hf hg hb.folded hγ (potential_test h) r
  rw [contact h] at ht
  have hi := mul_le_mul_of_nonneg_left (sub_le_sub_left (support h (to_datum hg h₂))
    (information f)) hr
  linarith only [hi,ht,production h hb hγ hs hd]

theorem inequality (hf : LogSlice f c C a A L) (hg : LogSlice g c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hs : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) (hr : 0 ≤ r) :
    r * (information f - information g) + diss b γ f / 2 ≤
      ((4*L)^2+6*(4*L)) * defect b γ f g r := by
  obtain ⟨F,hF,h₁,hf'⟩ := approximation hf
  obtain ⟨G,hG,h₂,hg'⟩ := approximation hg
  have hi := (information_limit hF hf').sub (information_limit hG hg')
  have he := defect_limit hF hG hf' hg' hb.folded hγ r
  have hc := diss_limit hb.folded hγ hF hf'
  exact le_of_tendsto_of_tendsto' ((hi.const_mul r).add (hc.div_const 2)) (he.const_mul _)
    (fun n => tangent (hF n) (hG n) (h₁ n) (h₂ n) hb hγ hs hd hr)

end Center
end Fisher
end FengWangKac.Boltzmann
