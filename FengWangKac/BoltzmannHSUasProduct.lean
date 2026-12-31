import FengWangKac.BoltzmannHSUasSpin

/-! # Product expectations and the active pair in a tensor collision -/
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

theorem insert_pair_integral (i : Fin (k+1)) (G : Configuration (k+2) → ℝ) :
    (∫ V, G V) = ∫ z : Pair × Configuration k, G (pairInsert i z.1 z.2) := by
  let A : Velocity × Configuration (k+1) ≃ᵐ Configuration (k+2) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => Velocity) 0).symm
  let B : Velocity × Configuration k ≃ᵐ Configuration (k+1) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => Velocity) i).symm
  let E : Pair × Configuration k ≃ᵐ Configuration (k+2) :=
    (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (.refl _)).trans
      (MeasurableEquiv.prodAssoc.trans
      ((MeasurableEquiv.prodCongr (.refl _) B).trans A))
  have hA : MeasurePreserving A := (volume_preserving_piFinSuccAbove (fun _ => Velocity) 0).symm
  have hB : MeasurePreserving B := (volume_preserving_piFinSuccAbove (fun _ => Velocity) i).symm
  have hE : MeasurePreserving E :=
    hA.comp (((MeasurePreserving.id volume).prod hB).comp
      ((measurePreserving_prodAssoc volume volume volume).comp
        (Measure.measurePreserving_swap.prod (MeasurePreserving.id volume))))
  exact (hE.integral_comp' G).symm

theorem tensor_test (ψ h : Velocity → ℝ) (k : ℕ) :
    expect (tensorDensity (N := k) h) (tensorDensity ψ) =
      (∫ v, ψ v * h v)^k := by
  rw [← integral_tensorDensity]
  unfold expect
  simp only [tensorDensity,Finset.prod_mul_distrib]

theorem tensor_collide (hi : Integrable (motion h ψ) W.law) (i : Fin (k+1)) :
    expect (tensorDensity h)
      (Boltzmann.step W i.succ 0 (tensorDensity ψ ∘ select (observe (k+1)))) =
        flow W h ψ * (∫ v, ψ v * h v)^k := by
  rw [pairStep_integral hi,← tensor_test,expect,expect,insert_pair_integral i,
    Measure.volume_eq_prod (α := Pair),← integral_prod_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [tagged_step]
  rw [pairInsert,tensorDensity_insertVelocity,tensorDensity_insertVelocity]
  unfold product
  ring

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
