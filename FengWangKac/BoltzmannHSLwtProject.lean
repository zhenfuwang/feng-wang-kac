import FengWangKac.BoltzmannHSLwtProduct
import FengWangKac.LargeNumbersPivot

/-! # Integrating out the unobserved label of a tensor collision -/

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

open Continuation Continuation.PairLimit Continuation.Viscosity
variable {u₁ : ℝ → Velocity → ℝ} {f₁ : Velocity → ℝ}
variable {P₁ : Scheme b γ f₀} {ρ : ℕ → ℕ}

open Partial.Smoothing

open Continuation.Fluctuation
variable {W₁ : Rate}

theorem tensor_consistent (hf : PositiveDensity f₁) (ι : Fin k ↪ Fin n) :
    HasMarginalDensity (tensorDensity f₁) (tensorDensity f₁) ι := by
  have hnn := ae_of_all volume (fun V : Configuration n => tensorDensity_pos hf.pos V)
  have he : ExchangeableDensity (tensorDensity (N := n) f₁) :=
    fun σ => ae_of_all _ (fun V => tensorDensity_permute f₁ V σ)
  have hp : EntropyPair (tensorDensity (N := n) f₁) (tensorDensity f₁) := by
    refine ⟨hnn.mono fun _ hv => hv.le,hnn,tensorDensity_mass_one hf.mass,
      tensorDensity_mass_one hf.mass,?_⟩
    refine (integrable_zero _ _ _).congr ?_
    filter_upwards [hnn] with V hv
    rw [entropyDensity,div_self hv.ne',log_one,mul_zero]
  have hk : k ≤ n := by simpa using Fintype.card_le_of_embedding ι
  rw [← tensor_block hf hk]
  exact he.all_marginals hp hf hk ι

theorem observe_insert (v : Velocity) (V : Configuration k) :
    select (observe k) (insertVelocity 0 v V) = V := by
  funext i
  simpa only [Fin.succAbove_zero] using insertVelocity_other 0 v V i

theorem step_insert (W : Rate) (hp : PositiveDensity f₁)
    (i : Fin k) (v : Velocity) (V : Configuration k) :
    Boltzmann.step W i.succ 0 (tensorDensity f₁) (insertVelocity 0 v V) =
      Boltzmann.excess W f₁ (V i,v) * f₁ v * tensorDensity f₁ V := by
  have hij := Fin.succ_ne_zero i
  let Y := insertVelocity 0 v V
  have hs : extract i.succ 0 Y = (V i,v) := by
    have h : Y i.succ = V i := by
      simpa only [Fin.succAbove_zero] using insertVelocity_other 0 v V i
    exact Prod.ext h (insertVelocity_same 0 v V)
  rw [step_product W hij,← excess_product hp,mul_assoc,← split_product hij]
  rw [show extract i.succ 0 (insertVelocity 0 v V) = (V i,v) from hs,
    tensorDensity_insertVelocity]
  ring

theorem step_project (hi : PairIntegrable W₁ f₁) (hp : PositiveDensity f₁)
    (i : Fin k) (hm : Measurable P₀) (hb : ∀ V, ‖P₀ V‖ ≤ M) :
    Integrable (fun V => P₀ V * (projection W₁ f₁ (V i) * tensorDensity f₁ V)) ∧
    (∫ Y, P₀ (select (observe k) Y) * Boltzmann.step W₁ i.succ 0 (tensorDensity f₁) Y) =
      ∫ V, P₀ V * (projection W₁ f₁ (V i) * tensorDensity f₁ V) := by
  let E : Velocity × Configuration k ≃ᵐ Configuration (k+1) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => Velocity) 0).symm
  have hE : MeasurePreserving E := (volume_preserving_piFinSuccAbove (fun _ => Velocity) 0).symm
  let G := fun Y => P₀ (select (observe k) Y) * Boltzmann.step W₁ i.succ 0 (tensorDensity f₁) Y
  have hG : Integrable G := (step_int hi hp (Fin.succ_ne_zero i)).bdd_mul
    (hm.comp (select_regular _).continuous.measurable).aestronglyMeasurable ⟨_,fun Y => hb _⟩
  have hG' : Integrable (G ∘ E) (volume.prod volume) :=
    hE.integrable_comp_of_integrable hG
  have ha : (fun V => ∫ v, (G ∘ E) (v,V)) =
      fun V => P₀ V * (projection W₁ f₁ (V i) * tensorDensity f₁ V) := by
    funext V
    change (∫ v, P₀ (select (observe k) (insertVelocity 0 v V)) *
      Boltzmann.step W₁ i.succ 0 (tensorDensity f₁) (insertVelocity 0 v V)) = _
    simp_rw [observe_insert,step_insert W₁ hp,integral_const_mul,integral_mul_const,projection]
  rw [← ha]
  exact ⟨hG'.integral_prod_right,(hE.integral_comp' G).symm.trans (integral_prod_symm _ hG')⟩

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
