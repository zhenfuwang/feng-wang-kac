import FengWangKac.BoltzmannHSUbbPass

/-! # The directional inequality with an explicit majorant on each time interval -/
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

def fixedPrice (A₀ : Mixture b γ f I U₀) (u : ℝ → Velocity → ℝ)
    (B E : ℝ → ℝ) (t : ℝ) := B t * mixtureGap A₀ u t + E t * (1+I^2)

def comparisonPrice (A₀ : Mixture b γ f I U₀) (u : ℝ → Velocity → ℝ)
    (B E : ℝ → ℝ) (κ C : ℝ) (m : ℕ) (t : ℝ) :=
  fixedPrice A₀ u B E t + discrepancy (full b γ) (approximate b γ m) (u t) +
    tailCost b γ κ (information f) C m * (1+I^2)

theorem Mixture.fixed_int (A₀ : Mixture b γ f I U₀) (H : S.Limit φ u)
    (hs : 0 ≤ s) (hB : IntegrableOn B₂ (Ioc s t)) (hE : IntegrableOn E₂ (Ioc s t)) :
    IntegrableOn (fixedPrice A₀ u B₂ E₂) (Ioc s t) :=
  (A₀.gap_mul_int H hs hB).add (hE.mul_const _)

theorem Mixture.price_int (A₀ : Mixture b γ f I U₀) (H : S.Limit φ u)
    (hs : 0 ≤ s) (hB : IntegrableOn B₂ (Ioc s t)) (hE : IntegrableOn E₂ (Ioc s t))
    (κ C : ℝ) (m : ℕ) :
    IntegrableOn (comparisonPrice A₀ u B₂ E₂ κ C m) (Ioc s t) := by
  have hi := (gap_integrable H t (approximate_le b γ m)).mono_set (Ioc_subset_Ioc_left hs)
  exact ((A₀.fixed_int H hs hB hE).add hi).add (integrableOn_const measure_Ioc_lt_top.ne)

theorem Mixture.price_bound (A₀ : Mixture b γ f I U₀) (H : S.Limit φ u)
    (P : Parameters γ κ n) (hκ : VerySoft κ) (h₀ : κ < γ)
    (hc : Approximable C) (m : ℕ) (ht : 0 ≤ t)
    (hr : TransferBound (approximate b γ m) (u t) (B₂ t) (E₂ t))
    (he : 0 ≤ E₂ t) :
    derivativeAt A₀ P.smoother P.M P.τ u t ≤
      comparisonPrice A₀ u B₂ E₂ κ C m t + remainder P (A₀.mix t) (u t) b m := by
  have hf := H.density t ht
  have hK := inverse_of_limit H ht
  have hk : 0 ≤ information f := (integral_nonneg (μ := (volume : Measure Velocity))
    (fun v => mul_nonneg (inverse_nn (v-0)) (hf.nonneg v))).trans (hK 0).le
  have hd := P.direction hc (A₀.mix t) hf hK hk S.soft hκ h₀ S.base
    (H.difference_integrable ht) m hr he
  exact hd.trans_eq (by unfold comparisonPrice fixedPrice mixtureGap remainder; ring)

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
