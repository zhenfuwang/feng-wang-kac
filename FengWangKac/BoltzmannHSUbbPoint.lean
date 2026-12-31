import FengWangKac.BoltzmannHSUbbUniform

/-! # Pointwise drift comparison with arbitrary spatial cutoff subsequences -/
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

theorem Mixture.eventual_drift (A₀ : Mixture b γ f I U₀) (H : S.Limit φ u)
    (hd : Diagonal D₁) (hκ : VerySoft κ) (h₀ : κ < γ)
    (hc : Approximable C) (ht : 0 ≤ t)
    (hr : TransferAt b γ (u t) (B₂ t) (E₂ t)) (he : 0 ≤ E₂ t) :
    ∀ ε > (0:ℝ), ∀ᶠ i in atTop,
      derivativeAt A₀ (D₁ i).smoother (D₁ i).M (D₁ i).τ u t ≤
        fixedPrice A₀ u B₂ E₂ t + ε := by
  intro ε hε
  have hε' : 0 < ε/3 := by positivity
  have hd₀ : Tendsto (fun j => fraction j * (mixtureGap A₀ u t + (1+I^2))) atTop
      (𝓝 0) := by simpa only [zero_mul] using
        fraction_limit.mul_const (mixtureGap A₀ u t + (1+I^2))
  obtain ⟨j,hj⟩ := (hd₀.eventually (gt_mem_nhds hε')).exists
  have ht₀ : Tendsto (fun m => discrepancy (full b γ) (approximate b γ m) (u t) +
      tailCost b γ κ (information f) C m * (1+I^2)) atTop (𝓝 0) := by
    simpa only [zero_mul,add_zero] using (gap_zero H ht).add
      ((tailCost_zero S.base h₀ (information f) C).mul_const (1+I^2))
  obtain ⟨m,hm,hm'⟩ := ((hr (fraction j) (fraction_range j).1).and_eventually
    (ht₀.eventually (gt_mem_nhds hε'))).exists
  have hu := hd.remainder (A₀.mix t) (H.density t ht) (H.difference_integrable ht) m
  filter_upwards [hu.eventually (gt_mem_nhds hε')] with i hi
  have hv := A₀.price_bound H (D₁ i) hκ h₀ hc m ht
    (B₂ := fun t => B₂ t + fraction j) (E₂ := fun t => E₂ t + fraction j) hm
      (add_nonneg he (fraction_range j).1.le)
  unfold comparisonPrice fixedPrice at hv
  unfold fixedPrice
  linarith only [hv,hj,hm',hi]

theorem positive_excess {X : ℕ → ℝ}
    (h : ∀ ε > (0:ℝ), ∀ᶠ i in atTop, X i ≤ x + ε) :
    Tendsto (fun i => max 0 (X i - x)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [h (ε/2) (half_pos he)] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (le_max_left _ _)]
  exact max_lt he (by linarith)

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
