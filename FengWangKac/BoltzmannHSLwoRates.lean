import FengWangKac.BoltzmannHSLwoSelect

/-! # Finite-particle BBGKY action at all observed orders -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

namespace Marginal
open LongTime KacFisherPropagation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

variable {U : Rate} {P₁ : Configuration (k+1) → ℝ}

def collision (U : Rate) (F G : Configuration n → ℝ) (i j : Fin n) :=
  ∫ V, F V * Boltzmann.step U i j G V

def internal (U : Rate) (P G : Configuration k → ℝ) := pairs (collision U P G)

def external (U : Rate) (Q : Configuration (k+1) → ℝ) (G : Configuration k → ℝ) :=
  ∑ p : Fin k, collision U Q (G ∘ select (observe k)) p.succ 0

def drift (U : Rate) (n : ℕ) (P : Configuration k → ℝ) (Q : Configuration (k+1) → ℝ)
    (G : Configuration k → ℝ) :=
  ((n:ℝ)-1)⁻¹ * (internal U P G + (n-k:ℕ)*external U Q G)

theorem collision_select (U : Rate) (hf : PositiveDensity f₀)
    (h : EntropyPair F (tensorDensity f₀)) (he : ExchangeableDensity F)
    (hk : k ≤ n) (ι : Fin k ↪ Fin n) (hp : Measurable P₀) (p q : Fin k) :
    collision U F (P₀ ∘ select ι) (ι p) (ι q) =
      collision U (marginalDensity hk F) P₀ p q := by
  rw [collision,select_step,collision]
  simpa only [select,Function.comp_apply] using
    (Sharp.Lower.marginal_test hf h he hk ι (measurable_step U p q hp)).2

theorem collision_partner (U : Rate) (hf : PositiveDensity f₀)
    (h : EntropyPair F (tensorDensity f₀)) (he : ExchangeableDensity F)
    (hk : k+1 ≤ n) (ι : Fin k ↪ Fin n) (hp : Measurable P₀) (p : Fin k)
    (j : Fin n) (hj : j ∈ outside ι) :
    collision U F (P₀ ∘ select ι) (ι p) j =
      collision U (marginalDensity hk F) (P₀ ∘ select (observe k)) p.succ 0 := by
  rw [collision,partner_step U ι hj,collision]
  simpa only [select,Function.comp_apply] using
    (Sharp.Lower.marginal_test hf h he hk (prepend ι hj)
      (measurable_step U p.succ 0 (hp.comp (select_regular (observe k)).continuous.measurable))).2

theorem action_eq (hf : PositiveDensity f₀)
    (h : EntropyPair F (tensorDensity f₀)) (he : ExchangeableDensity F)
    (hF : FisherLaw F I) (hb : First b) (hγ : VerySoft γ)
    (hk : k+1 ≤ n) (ι : Fin k ↪ Fin n) (hp : Lip P₀ L) :
    action b γ F (P₀ ∘ select ι) =
      drift (full b γ) n (marginalDensity (Nat.le_of_succ_le hk) F) (marginalDensity hk F) P₀ := by
  rw [(hF.master hb hγ (hp.pull ι)).2,drift]
  congr 1
  apply split_pairs ι (collision (full b γ) F (P₀ ∘ select ι))
    (collision (full b γ) (marginalDensity (Nat.le_of_succ_le hk) F) P₀)
    (fun p => collision (full b γ) (marginalDensity hk F) (P₀ ∘ select (observe k)) p.succ 0)
  · intro i j
    simp only [collision,step_swap _ i j]
  · intro i
    simp [collision]
  · exact collision_select _ hf h he _ ι hp.cont.measurable
  · exact collision_partner _ hf h he _ ι hp.cont.measurable
  · intro i hi j hj
    simp [collision,outside_step _ hi hj]

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
