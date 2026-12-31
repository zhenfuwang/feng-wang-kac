import FengWangKac.BoltzmannHSUauMoving

/-! # Mixed derivative and uniform difference-quotient bound for the capped comparison -/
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
def drift (Λ₀ : DeFinetti Y I) (ψ : Velocity → ℝ) (W : Rate) (M τ x q : ℝ) :=
  q * average Λ₀ ψ (sensitivity M τ x) - response Λ₀ ψ W (active M τ x)

theorem Mixture.line_derivative (A₀ : Mixture b γ f I U₀) (hp : SmoothProbe ψ K L)
    (hM : 0 < M) (hl : 0 < τ) (ht : 0 ≤ t) (x q : ℝ) :
    HasDerivWithinAt (fun s => average (A₀.mix s) ψ (penalty M τ (line x q t s)))
      (drift (A₀.mix t) ψ (full b γ) M τ x q) (Ici 0) t := by
  have hx := A₀.reference_slope hp hM hl ht x q
  have hy := hasDerivWithinAt_iff_tendsto_slope.mp (A₀.penalty_deriv hp ht M τ x)
  rw [hasDerivWithinAt_iff_tendsto_slope,drift,sub_eq_add_neg]
  refine (hx.add hy).congr (fun s => ?_)
  simp only [slope_def_module,smul_eq_mul,line_self]
  ring

theorem Mixture.penalty_modulus (A₀ : Mixture b γ f I U₀) (hp : SmoothProbe ψ K L)
    (hM : 0 < M) (hl : 0 < τ) (hs : 0 ≤ s) (ht : 0 ≤ t) (x : ℝ) :
    ‖average (A₀.mix s) ψ (penalty M τ x) -
      average (A₀.mix t) ψ (penalty M τ x)‖ ≤ τ⁻¹ * |x| * cost b K I * ‖s-t‖ := by
  refine A₀.modulus hp ht hs (active_slice M τ x).neg (penalty_right _ _ _) (by positivity)
    (fun y hy => ?_)
  rw [norm_neg,Real.norm_of_nonneg (active_range _ _ _ _).1]
  exact active_bound hM hl x hy.1

theorem Mixture.line_modulus (A₀ : Mixture b γ f I U₀) (hp : SmoothProbe ψ K L)
    (hM : 0 < M) (hl : 0 < τ) (hs : 0 ≤ s) (ht : 0 ≤ t) (x q : ℝ) :
    ‖average (A₀.mix s) ψ (penalty M τ (line x q t s)) -
      average (A₀.mix t) ψ (penalty M τ x)‖ ≤
      (|q| + τ⁻¹ * |x| * cost b K I) * ‖s-t‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (average (A₀.mix s) ψ (penalty M τ x)) _).trans ?_
  refine (add_le_add (hp.penalty_lip (A₀.mix s) M τ x (line x q t s))
    (A₀.penalty_modulus hp hM hl hs ht x)).trans_eq ?_
  rw [line_sub,norm_mul,Real.norm_eq_abs q]
  ring

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
