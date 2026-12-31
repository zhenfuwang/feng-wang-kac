import FengWangKac.BoltzmannHSLwtProduct

/-! # Convergence of cutoff actions against Fisher-controlled particle laws -/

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

theorem any_jump (hl : Lip G L) (h : i ≠ j) (hw : ∀ x, W₁ x ≤ full b γ x)
    (V : Configuration n) (σ : Direction) :
    let p := extract i j V
    ‖W₁ (p,σ) * jumpDiff i j G V σ‖ ≤
      (L * factor γ (speed p)) * (b (dot (incoming p) σ)*arccos (dot (incoming p) σ)) := by
  intro p
  refine le_trans ?_ (jump_bound hl h b γ V σ)
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (W₁.nonneg _),
    Real.norm_of_nonneg ((full b γ).nonneg _)]
  exact mul_le_mul_of_nonneg_right (hw _) (norm_nonneg _)

theorem any_step (hl : Lip G L) (h : i ≠ j) (hw : ∀ x, W₁ x ≤ full b γ x)
    (hb : First b) (V : Configuration n) :
    ‖Boltzmann.step W₁ i j G V‖ ≤
      (L * angularCost b) * factor γ (speed (extract i j V)) := by
  let p := extract i j V
  refine (norm_integral_le_of_norm_le
    ((hb.moment (incoming p)).const_mul (L * factor γ (speed p)))
    (ae_of_all _ (any_jump hl h hw V))).trans_eq ?_
  rw [integral_const_mul,angularCost_eq]
  ring

theorem truncated_step (hl : Lip G L) (h : i ≠ j) (hb : First b) (γ : ℝ)
    (V : Configuration n) : Tendsto (fun m => Boltzmann.step (Fluctuation.approximate b γ m) i j G V)
      atTop (𝓝 (Boltzmann.step (full b γ) i j G V)) := by
  let p := extract i j V
  have h₀ : Tendsto fraction atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨fraction_limit,Eventually.of_forall fun m => (fraction_range m).1⟩
  refine tendsto_integral_of_dominated_convergence _
    (fun m => ((Fluctuation.approximate b γ m).measurable.comp measurable_prodMk_left).aestronglyMeasurable.mul
      (continuous_jumpDiff hl.cont i j V).aestronglyMeasurable)
    ((hb.moment (incoming p)).const_mul (L * factor γ (speed p)))
    (fun m => ae_of_all _ (any_jump hl h (approximate_le b γ m) V)) ?_
  filter_upwards with σ
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h₀.eventually (eventually_full hb.folded γ (p,σ))] with m hm
  rw [Fluctuation.approximate,hm]

theorem cutoff_collision (hf : FisherLaw F I) (hl : Lip G L) (h : i ≠ j) (hb : First b)
    (hγ : VerySoft γ) : Tendsto (fun m => collision (Fluctuation.approximate b γ m) F G i j) atTop
      (𝓝 (collision (full b γ) F G i j)) := by
  have hd := (hf.factor_int hγ h).scale (mul_nonneg hl.nonneg (angularCost_nonneg b))
  refine tendsto_integral_of_dominated_convergence _
    (fun m => hf.integrable.aestronglyMeasurable.mul
      (measurable_step (Fluctuation.approximate b γ m) i j hl.cont.measurable).aestronglyMeasurable)
    hd.integrable (fun m => ?_) (ae_of_all _ fun V =>
      (truncated_step hl h hb γ V).const_mul _)
  filter_upwards [hf.nonneg] with V hv
  rw [norm_mul,Real.norm_of_nonneg hv,mul_comm (F V),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (any_step hl h (approximate_le b γ m) hb V) hv

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
