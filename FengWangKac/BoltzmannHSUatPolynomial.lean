import FengWangKac.BoltzmannHSUatMixture

/-! # Polynomial primitives along the mixed hierarchy -/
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
def primitive (Q : ℝ → ℝ) (x : ℝ) := ∫ y in (0:ℝ)..x, Q y

theorem primitive_monomial (C : ℝ) (n : ℕ) :
    primitive (fun x => C * x^n) = fun x => (C / ((n:ℝ)+1)) * x^(n+1) := by
  funext x
  rw [primitive,intervalIntegral.integral_const_mul,integral_pow,zero_pow (Nat.succ_ne_zero n),
    sub_zero]
  ring

theorem primitive_add (h₁ : Continuous Φ₁) (h₂ : Continuous Φ₂) :
    primitive (fun x => Φ₁ x + Φ₂ x) = fun x => primitive Φ₁ x + primitive Φ₂ x := by
  funext x
  exact intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)

theorem primitive_continuous (h : Continuous Q) : Continuous (primitive Q) :=
  intervalIntegral.continuous_primitive h.intervalIntegrable 0

theorem Mixture.poly_response (A₀ : Mixture b γ f I U₀) (hp : SmoothProbe ψ K M)
    (p : Polynomial ℝ) :
    ContinuousOn (fun t => response (A₀.mix t) ψ (full b γ) (fun x => p.eval x)) (Ici 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hi hj =>
    simp only [show (fun x => (p+q).eval x) = fun x => p.eval x + q.eval x from
      funext fun _ => Polynomial.eval_add,hp.response_add _ A₀.moment A₀.soft p.continuous q.continuous]
    exact hi.add hj
  | monomial n a =>
    simp only [show (fun x => (Polynomial.monomial n a).eval x) = fun x => a * x^n from
      funext fun _ => Polynomial.eval_monomial,response_scale]
    exact continuousOn_const.mul (A₀.monomial_cont hp n)

theorem Mixture.poly_primitive (A₀ : Mixture b γ f I U₀) (hp : SmoothProbe ψ K M)
    (ht : 0 ≤ t) (p : Polynomial ℝ) :
    HasDerivWithinAt (fun s => average (A₀.mix s) ψ (primitive (fun x => p.eval x)))
      (response (A₀.mix t) ψ (full b γ) (fun x => p.eval x)) (Ici 0) t := by
  induction p using Polynomial.induction_on' with
  | add p q hi hj =>
    have he : (fun x => (p+q).eval x) = fun x => p.eval x + q.eval x := funext fun _ => Polynomial.eval_add
    simp only [he,primitive_add p.continuous q.continuous,
      hp.average_add _ (primitive_continuous p.continuous) (primitive_continuous q.continuous),
      hp.response_add _ A₀.moment A₀.soft p.continuous q.continuous]
    exact hi.add hj
  | monomial n a =>
    have he : (fun x => (Polynomial.monomial n a).eval x) = fun x => a * x^n :=
      funext fun _ => Polynomial.eval_monomial
    simp only [he,primitive_monomial,average_scale,response_scale]
    convert (A₀.monomial hp ht n).const_mul (a / ((n:ℝ)+1)) using 1
    field_simp

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
