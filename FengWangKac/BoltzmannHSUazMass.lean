import FengWangKac.BoltzmannHSUazTransfer

/-! # Positive mass difference and spatial smoothing errors under the mixing measure -/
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

def total (Λ₀ : DeFinetti Y I) (f : Velocity → ℝ) :=
  ∫ ξ, positiveMass f (Λ₀.f ξ) ∂Λ₀.μ

def smoothingLoss (Λ₀ : DeFinetti Y I) (g : Velocity → ℝ) :=
  ∫ ξ, spreadError g (Λ₀.f ξ) ∂Λ₀.μ

theorem positive_meas (Λ₀ : DeFinetti Y I) (hf : Measurable f) :
    Measurable (fun ξ => positiveMass f (Λ₀.f ξ)) :=
  ((measurable_const.max ((hf.comp measurable_snd).sub Λ₀.joint)).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable

theorem total_int (Λ₀ : DeFinetti Y I) (hf : Density f) :
    Integrable (fun ξ => positiveMass f (Λ₀.f ξ)) Λ₀.μ :=
  (integrable_const (1:ℝ)).mono' (positive_meas Λ₀ hf.measurable).aestronglyMeasurable
    (ae_of_all _ fun ξ => (Real.norm_of_nonneg (positiveMass_range hf (Λ₀.density ξ)).1).le.trans
      (positiveMass_range hf (Λ₀.density ξ)).2)

theorem total_range (Λ₀ : DeFinetti Y I) (hf : Density f) :
    total Λ₀ f ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg fun ξ => (positiveMass_range hf (Λ₀.density ξ)).1,?_⟩
  exact (integral_mono (total_int Λ₀ hf) (integrable_const 1) (fun ξ =>
    (positiveMass_range hf (Λ₀.density ξ)).2)).trans_eq (by simp)

theorem loss_meas (Λ₀ : DeFinetti Y I) (hm : Measurable g) :
    Measurable (fun ξ => spreadError g (Λ₀.f ξ)) :=
  ((((joint_spread Λ₀ hm).comp measurable_swap).sub Λ₀.joint).abs.stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable

theorem loss_bound (hg : Smoothing g K 1) (hh : Density h) :
    ‖spreadError g h‖ ≤ 2 := by
  rw [spreadError,Real.norm_of_nonneg (velocityL1_nonneg _ _)]
  exact distance_densities (hg.normalized hh) hh

theorem loss_int (Λ₀ : DeFinetti Y I) (hg : Smoothing g K 1) :
    Integrable (fun ξ => spreadError g (Λ₀.f ξ)) Λ₀.μ :=
  (integrable_const (2:ℝ)).mono' (loss_meas Λ₀ hg.smooth.continuous.measurable).aestronglyMeasurable
    (ae_of_all _ fun ξ => loss_bound hg (Λ₀.density ξ))

theorem smoothingLoss_bound (Λ₀ : DeFinetti Y I) (hg : Smoothing g K 1) :
    smoothingLoss Λ₀ g ≤ 2 :=
  (integral_mono (loss_int Λ₀ hg) (integrable_const 2) (fun ξ =>
    distance_densities (hg.normalized (Λ₀.density ξ)) (Λ₀.density ξ))).trans_eq (by simp)

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
