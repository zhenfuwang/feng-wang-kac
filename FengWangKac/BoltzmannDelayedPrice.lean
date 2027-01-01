import FengWangKac.BoltzmannDelayedSquare

/-! # Uniform smallness of the physical gradient potential on the natural forward scale -/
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
namespace Delayed
variable {G₀ : Velocity → Velocity} {P₃ Q₃ Y₀ A₃ α₃ σ₀ : ℝ}
open Sharp.Sobolev
open TopologicalSpace

open Continuation.PairLimit Continuation.Partial
open Real
variable {J₂ A₂ H₂ C₀ L₂ G₂ δ₁ δ₂ : ℝ}
variable {Y₂ P₂ R₂ : ℕ → ℝ}

theorem price_of_square (hl : S.Limit φ u) (ht : 0 ≤ t) (hr : 0 < ρ) (hK : 0 < K)
    (h : ∀ w, Expected volume (fun v => GradientChaos.regularWeight γ ρ (w-v)^2 * u t v)
      (2*K^2)) :
    GradientChaos.price γ ρ (u t) ≤ (2+Fisher.information f)*K := by
  have hg := hl.canonical_slice ht
  have hi : Expected volume (fun v => ‖canonical (u t) v‖ ^ 2) (Fisher.information f) :=
    ⟨(memLp_two_iff_integrable_sq_norm hg.mem.aestronglyMeasurable).mp hg.mem,
      hl.fisher_solution.information ht⟩
  refine ciSup_le fun n => ?_
  let w := denseSeq Velocity n
  have hu := (h w).add (hi.scale (sq_nonneg K))
  have hc := (GradientChaos.charge_bound hl ht hr w).integrable
  have hh : ∀ v, K * GradientChaos.charge γ ρ (u t) w v ≤
      GradientChaos.regularWeight γ ρ (w-v)^2 * u t v +
        K^2 * ‖canonical (u t) v‖ ^ 2 := by
    intro v
    let a := GradientChaos.regularWeight γ ρ (w-v)
    let b := ‖canonical (u t) v‖
    change K*(a*(√(u t v)*b)) ≤ a^2*u t v + K^2*b^2
    have hp := (hl.density t ht).nonneg v
    nlinarith only [sq_nonneg (a*√(u t v)-K*b),
      congrArg (a^2 * ·) (Real.sq_sqrt hp),mul_nonneg (sq_nonneg a) hp,
      mul_nonneg (sq_nonneg K) (sq_nonneg b)]
  have hx := (integral_mono (hc.const_mul K) hu.integrable hh).trans hu.le
  rw [integral_const_mul] at hx
  exact (mul_le_mul_iff_of_pos_left hK).mp (hx.trans_eq (by ring))

theorem small_price (hl : S.Limit φ u) (hs : 0 ≤ s) (ha : 0 < A) (he : γ+2 = -A)
    (hH : 0 < H) (hε : 0 < ε) :
    ∃ d > (0:ℝ), ∀ ρ ∈ Ioo (0:ℝ) d, ∀ t ≥ s, t-s ≤ H*ρ^A →
      GradientChaos.price γ ρ (u t) ≤ ε * ρ^(-A) := by
  have hi := referenceFI_nn hl
  have hk : 0 < 2+Fisher.information f := by positivity
  obtain ⟨d,hd,h⟩ := small_square hl hs ha he hH (div_pos hε hk)
  refine ⟨d,hd,fun ρ hr t ht hτ => ?_⟩
  have hx := hr.1
  exact (price_of_square hl (hs.trans ht) hr.1 (h := h ρ hr t ht hτ)
    (by positivity)).trans_eq (by rw [← mul_assoc,mul_div_cancel₀ _ hk.ne'])

end Delayed
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
