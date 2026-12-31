import FengWangKac.BoltzmannHSLwtProject
import FengWangKac.BoltzmannHSLwtCutoff

/-! # Testing the full gain and loss difference against Lipschitz observables -/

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

theorem full_test (h : P₁.Limit ρ u₁) (ht : 0 ≤ t) (hp : PositiveDensity (u₁ t))
    (hb : First b) (hl : Lip G L) (hm : ∀ V, ‖G V‖ ≤ M) (hij : i ≠ j) :
    collision (full b γ) (tensorDensity (u₁ t)) G i j =
      ∫ V, G V * Boltzmann.step (full b γ) i j (tensorDensity (u₁ t)) V := by
  let F : Configuration n → ℝ := tensorDensity (u₁ t)
  let W (m : ℕ) := Fluctuation.approximate b γ m
  let z (m : ℕ) := ∫ V, G V * Boltzmann.step (W m) i j F V
  let a := ∫ V, G V * Boltzmann.step (full b γ) i j F V
  have hi := pair_finite h ht
  have hw (m : ℕ) := approximate_bounded hb.folded P₁.soft m
  have hj (m : ℕ) := pairIntegrable_of_bounded (hw m) hp.integrable
  have he (m : ℕ) : z m = collision (W m) F G i j :=
    step_symmetric (hw m) (tensorDensity_integrable hp.integrable)
      hl.cont.aestronglyMeasurable hm hij
  have hu (m : ℕ) : dist (z m) a ≤ M * discrepancy (full b γ) (W m) (u₁ t) := by
    rw [dist_comm,dist_eq_norm]
    have hn := (step_int hi hp hij)
    have hn' := (step_int (hj m) hp hij)
    unfold a z
    rw [← integral_sub (hn.bdd_mul hl.cont.aestronglyMeasurable ⟨_,hm⟩)
      (hn'.bdd_mul hl.cont.aestronglyMeasurable ⟨_,hm⟩)]
    refine le_trans (norm_integral_le_of_norm_le ((hn.sub hn').norm.const_mul M) ?_) ?_
    · filter_upwards with V
      rw [← mul_sub,norm_mul]
      exact mul_le_mul_of_nonneg_right (hm _) (norm_nonneg _)
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (step_gap hi (hj m) hp hij)
      ((norm_nonneg _).trans (hm 0))
  have hh : Tendsto z atTop (𝓝 a) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hd := (Fluctuation.gap_zero h ht).const_mul M
    rw [mul_zero] at hd
    exact squeeze_zero (fun _ => dist_nonneg) hu hd
  exact tendsto_nhds_unique_of_eventuallyEq
    (cutoff_collision (tensor_law h ht n) hl hij hb P₁.soft) hh
    (Eventually.of_forall fun m => (he m).symm)

theorem external_tensor (h : P₁.Limit ρ u₁) (ht : 0 ≤ t) (hp : PositiveDensity (u₁ t))
    (hb : First b) (hl : Lip P₀ L) (hm : ∀ V, ‖P₀ V‖ ≤ M) :
    external (full b γ) (tensorPath u₁ (k+1) t) P₀ =
      expect (tensorSlope k (u₁ t) (Viscosity.flux b γ (u₁ t))) P₀ := by
  have hu (i : Fin k) := step_project (pair_finite h ht) hp i hl.cont.measurable hm
  have he (i : Fin k) : collision (full b γ) (tensorPath u₁ (k+1) t)
      (P₀ ∘ select (observe k)) i.succ 0 =
      ∫ V, P₀ V * (projection (full b γ) (u₁ t) (V i) * tensorDensity (u₁ t) V) :=
    (full_test h ht hp hb (hl.pull (observe k)) (fun _ => hm _) (Fin.succ_ne_zero i)).trans (hu i).2
  simp only [external,he,expect]
  rw [← integral_finset_sum _ (fun i _ => (hu i).1)]
  refine integral_congr_ae ?_
  filter_upwards [tensor_derivative_eq h ht hp k] with V hV
  rw [hV,Finset.sum_mul,Finset.mul_sum]

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
