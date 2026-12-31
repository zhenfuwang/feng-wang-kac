import FengWangKac.BoltzmannHSUazMass

/-! # Approximation of the true total variation by the regularized functional -/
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

def conditionalValue (g f h : Velocity → ℝ) (M τ : ℝ) :=
  ∫ y, penalty M τ (f y) (spread g h y)

theorem Smoothing.value_exchange (hg : Smoothing g K 1) (Λ₀ : DeFinetti Y I)
    (hf : Density f) (hM : 0 < M) (hl : 0 < τ) :
    Integrable (fun ξ => conditionalValue g f (Λ₀.f ξ) M τ) Λ₀.μ ∧
    value Λ₀ g M τ f = ∫ ξ, conditionalValue g f (Λ₀.f ξ) M τ ∂Λ₀.μ := by
  have hm := joint_observable Λ₀ hg.smooth.continuous.measurable hf.measurable (penalty_cont M τ)
  have hi : Integrable (fun z : Velocity × Sample =>
      penalty M τ (f z.1) (spread g (Λ₀.f z.2) z.1)) (volume.prod Λ₀.μ) := by
    refine (hf.integrable.mul_prod (integrable_const (μ := Λ₀.μ) (1:ℝ))).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (penalty_nonneg hl _ _ _),mul_one]
    exact (penalty_le hM hl _ (hg.spread_range (Λ₀.density z.2) z.1).1).trans_eq
      (max_eq_right (hf.nonneg _))
  exact ⟨hi.integral_prod_right,(integral_prod _ hi).symm.trans (integral_prod_symm _ hi)⟩

theorem Smoothing.value_error (hg : Smoothing g K 1) (hf : Density f) (hh : Density h)
    (hM : 0 < M) (hl : 0 < τ) :
    ‖conditionalValue g f h M τ - positiveMass f h‖ ≤ regularError M τ f + spreadError g h := by
  have hs := hg.normalized hh
  have hm := (penalty_cont M τ).measurable.comp (hf.measurable.prodMk hs.measurable)
  have hi : Integrable (fun y => penalty M τ (f y) (spread g h y)) := by
    refine hf.integrable.mono' hm.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (penalty_nonneg hl _ _ _)]
    exact (penalty_le hM hl _ (hs.nonneg y)).trans_eq (max_eq_right (hf.nonneg _))
  have hj := regular_int hM hl hf
  have hk := (density_difference hs hh).integrable
  rw [conditionalValue,positiveMass,← integral_sub hi (positiveMass_int hf hh),
    regularError,spreadError,velocityL1,← integral_add hj hk]
  refine norm_integral_le_of_norm_le (hj.add'' hk) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs]
  exact penalty_error hM hl (hf.nonneg y) (h y) (hs.nonneg y)

theorem Smoothing.total_error (hg : Smoothing g K 1) (Λ₀ : DeFinetti Y I)
    (hf : Density f) (hM : 0 < M) (hl : 0 < τ) :
    ‖value Λ₀ g M τ f - total Λ₀ f‖ ≤ regularError M τ f + smoothingLoss Λ₀ g := by
  obtain ⟨hi,he⟩ := hg.value_exchange Λ₀ hf hM hl
  have hj : Integrable (fun _ : Sample => regularError M τ f) Λ₀.μ := integrable_const _
  have hk := loss_int Λ₀ hg
  rw [he,total,← integral_sub hi (total_int Λ₀ hf)]
  refine (norm_integral_le_of_norm_le (hj.add'' hk)
    (ae_of_all _ fun ξ => hg.value_error hf (Λ₀.density ξ) hM hl)).trans_eq ?_
  rw [integral_add hj hk]
  simp [smoothingLoss]

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
