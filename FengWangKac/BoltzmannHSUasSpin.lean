import FengWangKac.BoltzmannHSUasExchange

/-! # Reduction of one hierarchy collision to a tagged-pair test -/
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

def pairStep (W : Rate) (ψ : Velocity → ℝ) (p : Pair) :=
  ∫ σ, W (p,σ) * impact ψ (p,σ) ∂surface

theorem pairStep_integral (hi : Integrable (motion h ψ) W.law) :
    flow W h ψ = ∫ p, product h h p * pairStep W ψ p := by
  have hi' : Integrable (fun e => W e * motion h ψ e) events := W.pair.law_integrable.mp hi
  rw [flow_raw,integral_prod _ hi']
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [pairStep,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [motion,before]
  ring

def pairInsert (i : Fin (k+1)) (p : Pair) (V : Configuration k) :=
  insertVelocity 0 p.2 (insertVelocity i p.1 V)

theorem pair_succ (i : Fin (k+1)) (p : Pair) (V : Configuration k) (j : Fin (k+1)) :
    pairInsert i p V j.succ = insertVelocity i p.1 V j := by
  simpa only [Fin.succAbove_zero,pairInsert] using
    insertVelocity_other 0 p.2 (insertVelocity i p.1 V) j

theorem pair_extract (i : Fin (k+1)) (p : Pair) (V : Configuration k) :
    extract i.succ 0 (pairInsert i p V) = p := by
  exact Prod.ext ((pair_succ i p V i).trans (insertVelocity_same i p.1 V))
    (insertVelocity_same 0 p.2 (insertVelocity i p.1 V))

theorem tagged_collision (i : Fin (k+1)) (p : Pair) (V : Configuration k) (σ : Direction) :
    select (observe (k+1)) (collide i.succ 0 (pairInsert i p V) σ) =
      insertVelocity i (outgoing p σ).1 V := by
  rw [collide,if_neg (Fin.succ_ne_zero i),pair_extract]
  funext j
  change Boltzmann.replacePair i.succ 0 (pairInsert i p V) (outgoing p σ) j.succ = _
  by_cases h : j = i
  · rw [h,replace_first,insertVelocity_same]
  obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq h
  rw [Boltzmann.replacePair,if_neg (fun e => h (Fin.succ_injective _ e)),
    if_neg (Fin.succ_ne_zero j),pair_succ,← hl,insertVelocity_other,insertVelocity_other]

theorem tagged_step (W : Rate) (ψ : Velocity → ℝ) (i : Fin (k+1))
    (p : Pair) (V : Configuration k) :
    Boltzmann.step W i.succ 0 (tensorDensity ψ ∘ select (observe (k+1)))
      (pairInsert i p V) = pairStep W ψ p * tensorDensity ψ V := by
  rw [Boltzmann.step,pairStep,← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [Function.comp_apply,tagged_collision,pair_extract]
  rw [pairInsert,observe_insert,tensorDensity_insertVelocity,tensorDensity_insertVelocity]
  simp only [impact,before,after]
  ring

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
