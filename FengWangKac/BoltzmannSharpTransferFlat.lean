import FengWangKac.BoltzmannSharpTransferMarginal
import FengWangKac.BoltzmannSamplingPropagate

/-! # Right-hand flatness of every limiting marginal at pair factorization -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
variable {a₀' a₁' q₀' q₁' : Velocity → ℝ} {V₁ : ℝ → Velocity → ℝ}
variable {χ : ℝ → ℝ → ℝ}
variable {A₁ : Velocity → ℝ}

open Fluctuation

variable {K₀ K₁ L₁ B₁ E₁ : ℝ}
variable {D₀ : Parameters γ κ n} {D₁ : ℕ → Parameters γ κ n}
variable {B₂ E₂ : ℝ → ℝ} {X₁ : ℕ → ℝ → ℝ}
open Continuation.PairLimit
namespace SharpTransfer
variable {D₂ P₂ r₂' r₃' X₀ γ₀ α₀ A₂ Y₀ D₃ : ℝ}

open Renewal.Sampling
open ParticleFI.Marginal

def price (b : Angular) (f : Velocity → ℝ) (n : ℕ) :=
  (2:ℝ) * 2^n * error b f * (1+(√(Fisher.information f))^2)

theorem price_nn (hl : S.Limit φ u) (n : ℕ) : 0 ≤ price b f n := by
  have he := (costs hl).2
  unfold price
  positivity

theorem flat (hl : S.Limit φ u) (hb : First b)
    (ha : 0 < A) (he : γ+2 = -A) (hn : growth b γ f ≤ (n:ℝ)/2)
    (B : Mixture b γ f (√(Fisher.information f)) U₀)
    (hs : 0 ≤ s) (hp : U₀ 2 s =ᵐ[volume] tensorDensity (u s))
    (ht : s ≤ t) (k : ℕ) :
    Marginal.variation (U₀ k t) (tensorDensity (u t)) ≤
      k * price b f n * (t-s)^(2/A) := by
  have hz := mixture_zero hl hb hs B hp
  have hd : mixtureGap B u t ≤
      2^n * (error b f * (t-s)^(2/A) * (1+(√(Fisher.information f))^2)) := by
    rcases ht.eq_or_lt with rfl|ht'
    · rw [hz]
      have he' := (costs hl).2
      have h₀ : 0 ≤ s-s := by linarith
      positivity
    simpa only [hz,zero_add] using stability hl B ha he hn hs ht'
  have ht' := hs.trans ht
  have hi := mixture_distance (B.mix t) (hl.density _ ht') k
  simp only [max_eq_right ht'] at hi
  calc
    _ = ∫ V : Configuration k, |tensorDensity (u t) V - U₀ k t V| :=
      integral_congr_ae (ae_of_all _ fun _ => abs_sub_comm _ _)
    _ ≤ 2*k*mixtureGap B u t := hi
    _ ≤ _ := (mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ) ≤ 2*k)).trans_eq
      (by unfold price; ring)

end SharpTransfer
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
