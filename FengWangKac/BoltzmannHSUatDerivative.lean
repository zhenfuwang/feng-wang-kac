import FengWangKac.BoltzmannHSUatPrimitive

/-! # A nonlinear chain rule under de Finetti averaging -/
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
theorem Mixture.chain (A₀ : Mixture b γ f I U₀) (hp : SmoothProbe ψ K M)
    (ht : 0 ≤ t) (hQ : Continuous Q) (h : ∀ x, HasDerivAt Φ (Q x) x) :
    HasDerivWithinAt (fun s => average (A₀.mix s) ψ Φ)
      (response (A₀.mix t) ψ (full b γ) Q) (Ici 0) t := by
  have he : Φ = fun x => primitive Q x + Φ 0 := by
    funext x
    exact sub_eq_iff_eq_add.mp (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => h y) (hQ.intervalIntegrable 0 x)).symm
  refine primitive_on_halfline (A₀.continuous_response hp hQ) (fun s hs => ?_) ht
  rw [he,hp.average_add _ (primitive_continuous hQ) continuous_const,
    hp.average_add _ (primitive_continuous hQ) continuous_const,average_const,average_const,
    add_sub_add_right_eq_sub]
  exact A₀.primitive_balance hp hs hQ

theorem SmoothProbe.response_bound (hp : SmoothProbe ψ K M) (Λ₀ : DeFinetti Y I)
    (hb : FirstMoment b) (hγ : VerySoft γ)
    (hR : 0 ≤ R) (hh : ∀ x ∈ Icc 0 M, ‖Q x‖ ≤ R) :
    ‖response Λ₀ ψ (full b γ) Q‖ ≤ R * cost b K I := by
  have h₀ := (mixed_flow hp.toProbe Λ₀ hb hγ).scale hR
  refine (norm_integral_le_of_norm_le h₀.integrable (ae_of_all _ fun ξ => ?_)).trans h₀.le
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hh _ (hp.scalar_range (Λ₀.density ξ))) (norm_nonneg _)

theorem Mixture.modulus (A₀ : Mixture b γ f I U₀) (hp : SmoothProbe ψ K M)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hQ : Continuous Q) (h : ∀ x, HasDerivAt Φ (Q x) x)
    (hR : 0 ≤ R) (hh : ∀ x ∈ Icc 0 M, ‖Q x‖ ≤ R) :
    ‖average (A₀.mix t) ψ Φ - average (A₀.mix s) ψ Φ‖ ≤ R * cost b K I * ‖t-s‖ := by
  exact (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => A₀.chain hp hx hQ h)
    (fun x _ => hp.response_bound (A₀.mix x) A₀.moment A₀.soft hR hh) hs ht

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
