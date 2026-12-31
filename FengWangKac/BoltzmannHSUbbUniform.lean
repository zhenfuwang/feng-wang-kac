import FengWangKac.BoltzmannHSUbbBound

/-! # A common one-sided time majorant at a single bounded frequency -/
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

theorem trivial_row (hw : W.pair.Bounded R) (hf : Density f) :
    RowBound W f R := by
  intro ψ ha w
  refine (norm_integral_le_of_norm_le (hf.integrable.mul_const R)
    (ae_of_all _ fun v => ?_)).trans_eq ?_
  · rw [norm_mul,Real.norm_of_nonneg (hf.nonneg v)]
    exact mul_le_mul_of_nonneg_left (pairStep_bound hw ha _) (hf.nonneg v)
  rw [integral_mul_const,hf.mass,one_mul]

theorem Mixture.uniform_derivative (A₀ : Mixture b γ f I U₀) (H : S.Limit φ u)
    (P : Parameters γ κ n) (hκ : VerySoft κ) (h₀ : κ < γ)
    (hc : Approximable C) (ht : 0 ≤ t) :
    derivativeAt A₀ P.smoother P.M P.τ u t ≤
      8 * boundedRate b γ 0 + 4 * fluxPrice b γ f +
        tailCost b γ κ (information f) C 0 * (1+I^2) := by
  let B := fun _ : ℝ => 2*boundedRate b γ 0
  have hw := approximate_bounded S.base.folded S.soft 0
  have hh := H.density t ht
  have h₁ := A₀.price_bound H P hκ h₀ hc 0 ht
    (B₂ := B) (E₂ := fun _ => 0) ((trivial_row hw hh).transfer hh) le_rfl
  have h₂ := remainder_bound P (A₀.mix t) H ht 0
  have h₃ := (Real.le_norm_self _).trans (gap_bound H ht (approximate_le b γ 0))
  have h₄ : boundedRate b γ 0 * mixtureGap A₀ u t ≤ boundedRate b γ 0 :=
    mul_le_of_le_one_right hw.nonneg (A₀.gap_range H ht).2
  unfold comparisonPrice fixedPrice B at h₁
  linarith only [h₁,h₂,h₃,h₄]

def TransferAt (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (B E : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ᶠ m in atTop, TransferBound (approximate b γ m) f (B+ε) (E+ε)

theorem TransferBound.mono (hr : TransferBound W f B E₁) (hf : Density f)
    (hB : B ≤ B₁) (hE : E₁ ≤ K₁) :
    TransferBound W f B₁ K₁ := by
  intro h J ψ hh hJ hj ha
  exact (hr h J ψ hh hJ hj ha).trans
    (add_le_add (mul_le_mul_of_nonneg_right hB (positiveMass_range hf hh).1)
      (mul_le_mul_of_nonneg_right hE (by positivity)))

theorem transfer_of_row (hf : Density f)
    (hr : ∀ᶠ m in atTop, RowBound (approximate b γ m) f B) :
    TransferAt b γ f (2*B) 0 := by
  intro ε he
  exact (hr.mono fun m hm =>
    (hm.transfer hf).mono hf (le_add_of_nonneg_right he.le)
      (le_add_of_nonneg_right he.le)).frequently

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
