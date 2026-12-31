import FengWangKac.BoltzmannHSLwxDisintegration

/-! # Conditional expectations on the exchangeable sequence -/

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

variable {Z : ∀ n, ℝ → State n} {φ ψ : ℕ → ℕ}
variable {U : ∀ k, ℝ → Configuration k → ℝ}

open Continuation.Viscosity Sums

variable {A₁ : ∀ k, Configuration k → ℝ}

variable {f₁ g₁ j₁ d₁ : Velocity → ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {R₁ : Ω → Velocity → ℝ} {S₁ : ℕ → Ω → Velocity → ℝ}
variable {J₁ : Ω → ℝ} {J₂ : ℕ → Ω → ℝ}

variable {F₁ G₁ : Configuration (k+1) → ℝ}

variable {B₁ : Configuration k → Velocity → ℝ}
variable {T₁ : Configuration k × Velocity → ℝ}

variable {m : ℕ} {S : Sequence A₁}
variable {B₂ : ℕ → Configuration k → Velocity → ℝ}

theorem pull_integral {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'} {Y : Ω → Ω'}
    (hY : MeasurePreserving Y μ ν) {P : Ω' → ℝ} (hm : Measurable P) :
    (∫ x, P (Y x) ∂μ) = ∫ y, P y ∂ν := by
  rw [← hY.map_eq,integral_map hY.measurable.aemeasurable hm.aestronglyMeasurable]

theorem MeanCost.pull {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'} {Y : Ω' → Ω}
    (hc : MeanCost μ R₁ K) (hY : MeasurePreserving Y ν μ) : MeanCost ν (R₁ ∘ Y) K := by
  obtain ⟨J,hJ,he,hb⟩ := hc
  exact ⟨J ∘ Y,hJ.comp hY.measurable,⟨hY.integrable_comp_of_integrable he.integrable,
    (pull_integral hY hJ).trans_le he.le⟩,hY.quasiMeasurePreserving.ae hb⟩

theorem Sequence.prefix (S : Sequence A₁) (n : ℕ) :
    MeasurePreserving (firstLabels n) S.μ (blockLaw (A₁ n)) := S.read Fin.valEmbedding

/-- Put the queried label first, retaining the given order on the observations. -/
def future (h : k ≤ m) : Fin (k+1) ↪ ℕ where
  toFun := Fin.cons m Fin.val
  inj' := by
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Fin.cons_zero,Fin.cons_succ] at hij
    · rfl
    · omega
    · omega
    · exact congrArg Fin.succ (Fin.ext hij)

theorem future_eq (h : k ≤ m) (x : ℕ → Velocity) :
    (select (observe k) (observeLabels (future h) x),observeLabels (future h) x 0) =
      (firstLabels k x,x m) := by
  refine Prod.ext (funext fun i => ?_) ?_
  · change x (Fin.cons m (α := fun _ => ℕ) Fin.val i.succ) = _
    rw [Fin.cons_succ]
    rfl
  rfl

theorem Conditional.test_future (S : Sequence A₁) (B : Conditional A₁ I k)
    (h : k ≤ m) (hm : Measurable T₁) (hb : ∀ p, ‖T₁ p‖ ≤ M) :
    (∫ x, ∫ v, T₁ (firstLabels k x,v) * B.kernel (firstLabels k x) v ∂volume ∂S.μ) =
      ∫ x, T₁ (firstLabels k x,x m) ∂S.μ := by
  have h₁ : Measurable (fun W => ∫ v, T₁ (W,v) * B.kernel W v) :=
    (hm.mul B.joint).stronglyMeasurable.integral_prod_right'.measurable
  have h₂ : Measurable (fun V : Configuration (k+1) => T₁ (select (observe k) V,V 0)) :=
    hm.comp ((select_regular _).continuous.measurable.prodMk (measurable_pi_apply _))
  refine (pull_integral (S.prefix k) h₁).trans ((B.test T₁ _ hm hb).trans
    ((pull_integral (S.read (future h)) h₂).symm.trans ?_))
  exact integral_congr_ae (ae_of_all _ fun x => congrArg T₁ (future_eq h x))

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
