import FengWangKac.BoltzmannHSUarStrong

/-! # Testing the de Finetti representation against unbounded integrable probes -/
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
abbrev Sample := ℕ → Velocity
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

theorem tensor_measurable (Λ₀ : DeFinetti Y I) (k : ℕ) :
    Measurable (fun z : Sample × Configuration k => tensorDensity (Λ₀.f z.1) z.2) := by
  unfold tensorDensity
  exact Finset.measurable_prod _ fun i _ =>
    Λ₀.joint.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

theorem tensor_joint_int (Λ₀ : DeFinetti Y I) (k : ℕ) :
    Integrable (fun z : Sample × Configuration k => tensorDensity (Λ₀.f z.1) z.2)
      (Λ₀.μ.prod volume) := by
  refine (integrable_prod_iff (tensor_measurable Λ₀ k).aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun ξ => tensorDensity_integrable (Λ₀.density ξ).integrable,?_⟩
  refine (integrable_const (1:ℝ)).congr (ae_of_all _ fun ξ => ?_)
  simp only [Real.norm_of_nonneg (tensorDensity_nonneg (Λ₀.density ξ).nonneg _)]
  exact (tensorDensity_mass_one (Λ₀.density ξ).mass).symm

theorem exchange_joint (Λ₀ : DeFinetti Y I)
    (hm : Measurable P₀) (hi : Integrable (fun V => P₀ V * Y k V)) :
    Integrable (fun z : Sample × Configuration k => P₀ z.2 * tensorDensity (Λ₀.f z.1) z.2)
      (Λ₀.μ.prod volume) := by
  have hj := (tensor_joint_int Λ₀ k).prod_left_ae
  refine (integrable_prod_iff' ((hm.comp measurable_snd).mul
    (tensor_measurable Λ₀ k)).aestronglyMeasurable).mpr ⟨?_,hi.norm.congr ?_⟩
  · filter_upwards [hj] with V hV
    exact hV.const_mul (P₀ V)
  filter_upwards [Λ₀.tensor k] with V hV
  have hp : 0 ≤ ∫ ξ, tensorDensity (Λ₀.f ξ) V ∂Λ₀.μ :=
    integral_nonneg fun ξ => tensorDensity_nonneg (Λ₀.density ξ).nonneg _
  rw [hV,norm_mul,Real.norm_of_nonneg hp,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only [Function.comp_apply]
  rw [norm_mul,Real.norm_of_nonneg (tensorDensity_nonneg (Λ₀.density ξ).nonneg _)]

theorem exchange (Λ₀ : DeFinetti Y I)
    (hm : Measurable P₀) (hi : Integrable (fun V => P₀ V * Y k V)) :
    Integrable (fun ξ => expect (tensorDensity (Λ₀.f ξ)) P₀) Λ₀.μ ∧
    expect (Y k) P₀ = ∫ ξ, expect (tensorDensity (Λ₀.f ξ)) P₀ ∂Λ₀.μ := by
  have hj := exchange_joint Λ₀ hm hi
  refine ⟨hj.integral_prod_left,?_⟩
  unfold expect
  rw [integral_integral_swap hj]
  refine integral_congr_ae ?_
  filter_upwards [Λ₀.tensor k] with V hV
  rw [hV,integral_const_mul]

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
