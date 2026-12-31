import FengWangKac.BoltzmannHSUatPolynomial

/-! # Continuity of mixed observables and their responses by uniform approximation -/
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
theorem Mixture.poly_average (A₀ : Mixture b γ f I U₀) (hp : SmoothProbe ψ K M)
    (p : Polynomial ℝ) :
    ContinuousOn (fun t => average (A₀.mix t) ψ (fun x => p.eval x)) (Ici 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hi hj =>
    simp only [show (fun x => (p+q).eval x) = fun x => p.eval x + q.eval x from
      funext fun _ => Polynomial.eval_add,hp.average_add _ p.continuous q.continuous]
    exact hi.add hj
  | monomial n a =>
    simp only [show (fun x => (Polynomial.monomial n a).eval x) = fun x => a * x^n from
      funext fun _ => Polynomial.eval_monomial,average_scale]
    refine continuousOn_const.mul ?_
    cases n with
    | zero =>
      simp only [pow_zero,average_const]
      exact continuousOn_const
    | succ n =>
      exact fun t ht => (A₀.monomial hp ht n).continuousWithinAt

theorem polynomial_approximation (h : Continuous Q) (M : ℝ) :
    ∃ p : ℕ → Polynomial ℝ, ∀ i x, x ∈ Icc 0 M → ‖(p i).eval x - Q x‖ ≤ fraction i := by
  have he (i : ℕ) := exists_polynomial_near_of_continuousOn 0 M Q h.continuousOn
    (fraction i) (fraction_range i).1
  choose p hp using he
  exact ⟨p,fun i x hx => by simpa only [Real.norm_eq_abs] using (hp i x hx).le⟩

theorem uniform_halfline (X : ℕ → ℝ → ℝ) (Y : ℝ → ℝ) (C : ℝ)
    (h : ∀ n t, 0 ≤ t → ‖X n t - Y t‖ ≤ fraction n * C) :
    TendstoUniformlyOn X Y atTop (Ici 0) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  have hi : Tendsto (fun n => fraction n * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using fraction_limit.mul_const C
  filter_upwards [hi.eventually (gt_mem_nhds he)] with i hε
  intro t ht
  rw [dist_comm,dist_eq_norm]
  exact (h i t ht).trans_lt hε

theorem Mixture.continuous_average (A₀ : Mixture b γ f I U₀) (hp : SmoothProbe ψ K M)
    (h : Continuous Q) :
    ContinuousOn (fun t => average (A₀.mix t) ψ Q) (Ici 0) := by
  obtain ⟨p,hp'⟩ := polynomial_approximation h M
  refine (uniform_halfline (fun n t => average (A₀.mix t) ψ (fun x => (p n).eval x))
      _ 1 ?_).continuousOn (Eventually.of_forall fun n => A₀.poly_average hp (p n))
  exact fun i t _ => (hp.average_diff (A₀.mix t) (p i).continuous h (hp' i)).trans_eq
    (mul_one _).symm

theorem Mixture.continuous_response (A₀ : Mixture b γ f I U₀) (hp : SmoothProbe ψ K M)
    (h : Continuous Q) :
    ContinuousOn (fun t => response (A₀.mix t) ψ (full b γ) Q) (Ici 0) := by
  obtain ⟨p,hp'⟩ := polynomial_approximation h M
  refine (uniform_halfline (fun n t => response (A₀.mix t) ψ (full b γ)
    (fun x => (p n).eval x)) _ (cost b K I) ?_).continuousOn
      (Eventually.of_forall fun n => A₀.poly_response hp (p n))
  exact fun i t _ => hp.response_diff (A₀.mix t) A₀.moment A₀.soft
    (p i).continuous h (fraction_range i).1.le (hp' i)

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
