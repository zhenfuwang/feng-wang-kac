import FengWangKac.BoltzmannHSUatResponse

/-! # Pointwise mixed hierarchy with no measurable choice in time -/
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
structure Mixture (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (I : ℝ)
    (U : ∀ k, ℝ → Configuration k → ℝ) where
  hier : Hierarchy b γ f I U
  angle : First b
  moment : FirstMoment b
  soft : VerySoft γ
  mix : ∀ t, DeFinetti (fun k => U k (max 0 t)) I

variable {A₀ : Mixture b γ f I U₀}

theorem build_mixture (hu : Hierarchy b γ f I U₀) (hb : First b) (hγ : VerySoft γ)
    (hb' : FirstMoment b)
    (hd : ∀ Y, Consistent Y I → Nonempty (DeFinetti Y I)) :
    Nonempty (Mixture b γ f I U₀) :=
  ⟨⟨hu,hb,hb',hγ,fun t => Classical.choice (hd _ (hu.static (le_max_left 0 t)))⟩⟩

theorem Mixture.powers (A₀ : Mixture b γ f I U₀) (hp : SmoothProbe ψ K M)
    (ht : 0 ≤ t) (k : ℕ) :
    average (A₀.mix t) ψ (fun x => x^k) = expect (U₀ k t) (tensorDensity ψ) := by
  have h := hp.average_monomial (A₀.mix t) k
    (A₀.hier.law k _ (le_max_left 0 t)).integrable
  exact h.trans (by rw [max_eq_right ht])

theorem Mixture.drift_powers (A₀ : Mixture b γ f I U₀) (hp : SmoothProbe ψ K M)
    (ht : 0 ≤ t) (k : ℕ) :
    external (full b γ) (U₀ (k+2) t) (tensorDensity (N := k+1) ψ) =
      ((k:ℝ)+1)*response (A₀.mix t) ψ (full b γ) (fun x => x^k) := by
  have h := hp.external_monomial (A₀.mix t) A₀.angle A₀.soft A₀.moment
    (A₀.hier.law (k+2) _ (le_max_left 0 t))
  exact Eq.trans (by rw [max_eq_right ht]) h

theorem Mixture.monomial (A₀ : Mixture b γ f I U₀) (hp : SmoothProbe ψ K M)
    (ht : 0 ≤ t) (k : ℕ) :
    HasDerivWithinAt (fun s => average (A₀.mix s) ψ (fun x => x^(k+1)))
      (((k:ℝ)+1)*response (A₀.mix t) ψ (full b γ) (fun x => x^k)) (Ici 0) t := by
  obtain ⟨hr,_,_,_,hl,hM⟩ := hp.tensor (k+1)
  rw [← A₀.drift_powers hp ht k]
  exact (hier_derivative A₀.hier A₀.angle A₀.soft ht hr hl hM).congr
    (fun s hs => A₀.powers hp hs _) (A₀.powers hp ht _)

theorem Mixture.monomial_cont (A₀ : Mixture b γ f I U₀) (hp : SmoothProbe ψ K M)
    (k : ℕ) :
    ContinuousOn (fun t => response (A₀.mix t) ψ (full b γ) (fun x => x^k)) (Ici 0) := by
  obtain ⟨_,_,_,_,hl,_⟩ := hp.tensor (k+1)
  have hc := continuous_external A₀.hier A₀.angle A₀.soft hl
  refine (hc.div_const ((k:ℝ)+1)).congr fun t ht => ?_
  rw [A₀.drift_powers hp ht k]
  field_simp

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
