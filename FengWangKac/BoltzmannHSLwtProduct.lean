import FengWangKac.BoltzmannHSLwsFactor
import FengWangKac.BoltzmannHSUxGap

/-! # Fisher bounds for tensor powers along viscosity limits -/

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

def tensorPath (u : ℝ → Velocity → ℝ) (k : ℕ) (t : ℝ) : Configuration k → ℝ :=
  tensorDensity (u t)

theorem embed_tensor (hi : Integrable f₁) (n : ℕ) :
    embed (tensorDensity f₁) = tensorClass n f₁ :=
  Lp.ext ((embed_ae (tensorDensity_integrable hi)).trans (tensorClass_eq hi n).symm)

theorem tensor_limit (h : P₁.Limit ρ u₁) (ht : 0 ≤ t) (k : ℕ) :
    Tendsto (fun n => variation (tensorDensity (N := k) (P₁.path (ρ n) t))
      (tensorDensity (u₁ t))) atTop (𝓝 0) := by
  have hi := (h.density _ ht).integrable
  have hj (n) := (P₁.positive (ρ n) ht).integrable
  have hh := (Viscosity.embed_tendsto hj hi).mpr (h.strong t ht)
  have hc : Continuous (fun f : Viscosity.Space => tensorMap k fun _ => f) :=
    (tensorMap k).cont.comp (continuous_pi fun _ => continuous_id)
  have hv := (hc.tendsto _).comp hh
  rw [tendsto_iff_dist_tendsto_zero] at hv
  refine hv.congr' (Eventually.of_forall fun n => ?_)
  change _ = variation (tensorDensity (N := k) (P₁.path (ρ n) t)) (tensorDensity (u₁ t))
  rw [← dist_embed (tensorDensity_integrable (hj n)) (tensorDensity_integrable hi),
    embed_tensor (hj n),embed_tensor hi]
  rfl

theorem tensor_converges (h : P₁.Limit ρ u₁) (ht : 0 ≤ t) (k : ℕ) :
    Converges (fun n => tensorDensity (P₁.path (ρ n) t)) (tensorPath u₁ k t)
      (√(Fisher.information f₀)) := by
  refine ⟨Eventually.of_forall fun n => ?_,tensorDensity_integrable (h.density _ ht).integrable,
    tensor_limit h ht k⟩
  obtain ⟨_,_,_,_,_,hp⟩ := P₁.slice (ρ n) ht
  have hf := hp.density
  refine ⟨tensorDensity_integrable hf.integrable,ae_of_all _ fun _ =>
    (tensorDensity_pos hf.pos _).le,tensorDensity_mass_one hf.mass,sqrt_nonneg _,?_⟩
  intro i Y hy hk
  exact (ParticleFI.tensor_bound hp k i Y hy hk).trans (mul_le_mul_of_nonneg_right
    (sqrt_le_sqrt (P₁.information _ ht)) (sqrt_nonneg _))

theorem tensor_law (h : P₁.Limit ρ u₁) (ht : 0 ≤ t) (k : ℕ) :
    FisherLaw (tensorPath u₁ k t) (√(Fisher.information f₀)) :=
  (tensor_converges h ht k).closed

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
