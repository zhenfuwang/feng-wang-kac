import FengWangKac.BoltzmannHSUbaDiagonal

/-! # Universal bounds and pointwise convergence of the price of regularization -/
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

theorem velocity_gate (hf : Measurable f) (hi : Integrable h) (M : ℝ) :
    gateError M f h ≤ ∫ y, |h y| := by
  refine integral_mono (gate_error_int M hf hi) hi.abs (fun y => ?_)
  exact mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ (gate_range M _).1)

theorem Diagonal.price (hd : Diagonal D₁) (hf : Density f)
    (hi : Integrable (difference f) (full b γ).law) (m : ℕ) :
    Tendsto (fun j => priceOfReference (D₁ j) f b m) atTop (𝓝 0) := by
  have hq := flux_integrable hi
  have hm := TimeScore.flux_meas b γ hf.measurable
  simpa only [priceOfReference,add_zero,mul_zero] using
    ((hd.gate hf.measurable hq).add (hd.spatial hm hq)).add
      (((hd.regular hf).add (hd.spatial hf.measurable hf.integrable)).const_mul
        (boundedRate b γ m))

theorem price_bound (P : Parameters γ κ n) (H : S.Limit φ u) (ht : 0 ≤ t) (m : ℕ) :
    priceOfReference P (u t) b m ≤ 3*fluxPrice b γ f + 4*boundedRate b γ m := by
  have hh := H.density t ht
  have hi := flux_integrable (H.difference_integrable ht)
  have hq : (∫ y, |flux b γ (u t) y|) ≤ fluxPrice b γ f := by
    simpa only [Real.norm_eq_abs] using H.flux_l1 ht
  have h₁ := (velocity_gate hh.measurable hi P.M).trans hq
  have h₂ := P.smoothing.loss_l1 (TimeScore.flux_meas b γ hh.measurable) hi
  have h₃ := (regular_range P.capPos P.widthPos hh).2
  have h₄ : spreadError P.smoother (u t) ≤ 2 :=
    distance_densities (P.smoothing.normalized hh) hh
  have hR := boundedRate_nonneg S.base.folded S.soft m
  unfold priceOfReference
  have hx := mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) hR
  linarith only [h₁,h₂,hq,hx]

def remainder (P : Parameters γ κ n) (Λ₀ : DeFinetti Y I)
    (f : Velocity → ℝ) (b : Angular) (m : ℕ) :=
  priceOfReference P f b m + boundedRate b γ m * smoothingLoss Λ₀ P.smoother

theorem Diagonal.remainder (hd : Diagonal D₁) (Λ₀ : DeFinetti Y I) (hf : Density f)
    (hi : Integrable (difference f) (full b γ).law) (m : ℕ) :
    Tendsto (fun j => Comparison.remainder (D₁ j) Λ₀ f b m) atTop (𝓝 0) := by
  simpa only [Comparison.remainder,mul_zero,add_zero] using
    (hd.price hf hi m).add ((hd.mixed Λ₀).const_mul (boundedRate b γ m))

theorem remainder_bound (P : Parameters γ κ n) (Λ₀ : DeFinetti Y I)
    (H : S.Limit φ u) (ht : 0 ≤ t) (m : ℕ) :
    remainder P Λ₀ (u t) b m ≤ 3*fluxPrice b γ f + 6*boundedRate b γ m := by
  have hq := smoothingLoss_bound Λ₀ P.smoothing
  exact (add_le_add (price_bound P H ht m)
    (mul_le_mul_of_nonneg_left hq (boundedRate_nonneg S.base.folded S.soft m))).trans_eq
      (by ring)

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
