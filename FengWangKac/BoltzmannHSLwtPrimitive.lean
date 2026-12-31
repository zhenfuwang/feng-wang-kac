import FengWangKac.BoltzmannHSLwtDual

/-! # Differentiation of tested viscosity tensor powers -/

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

theorem test_product_int (hh : Measurable H) (hM : ∀ V, ‖H V‖ ≤ M) (Y : L1States n) :
    Integrable (fun V => H V * Y V) :=
  (L1.integrable_coeFn Y).bdd_mul hh.aestronglyMeasurable ⟨_,hM⟩

def testFunctional (hh : Measurable H) (hM : ∀ V, ‖H V‖ ≤ M) :
    L1States n →ₗ[ℝ] ℝ where
  toFun Y := expect Y H
  map_add' X Y := by
    unfold expect
    rw [← integral_add (test_product_int hh hM X) (test_product_int hh hM Y)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add X Y] with v hv
    rw [hv,Pi.add_apply,mul_add]
  map_smul' c X := by
    unfold expect
    rw [RingHom.id_apply,smul_eq_mul,← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c X] with v hv
    rw [hv,Pi.smul_apply,smul_eq_mul,mul_left_comm]

def testDual (hh : Measurable H) (hM : ∀ V, ‖H V‖ ≤ M) :
    L1States n →L[ℝ] ℝ :=
  (testFunctional hh hM).mkContinuous M fun X => by
    change ‖∫ V, H V * X V‖ ≤ M * ‖X‖
    rw [L1.norm_eq_integral_norm,← integral_const_mul]
    refine norm_integral_le_of_norm_le ((L1.integrable_coeFn X).norm.const_mul M) ?_
    filter_upwards with V
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)

theorem tensor_test_derivative (h : P₁.Limit ρ u₁) (ht : 0 ≤ t) (hp : PositiveDensity (u₁ t))
    (hb : First b) (hl : Lip P₀ L) (hM : ∀ V, ‖P₀ V‖ ≤ M) :
    HasDerivWithinAt (fun s => expect (tensorPath u₁ k s) P₀)
      (external (full b γ) (tensorPath u₁ (k+1) t) P₀) (Ici 0) t := by
  rw [external_tensor h ht hp hb hl hM]
  let E := testDual hl.cont.measurable hM
  let X := fun s => tensorClass k (u₁ s)
  have hv (s : ℝ) (hs : s ∈ Ici 0) : expect (tensorPath u₁ k s) P₀ = (E ∘ X) s := by
    change expect (tensorDensity (u₁ s)) P₀ = expect (tensorClass k (u₁ s)) P₀
    refine integral_congr_ae ?_
    filter_upwards [tensorClass_eq (h.density s hs).integrable k] with V hV
    rw [hV]
  exact (E.hasFDerivAt.comp_hasDerivWithinAt _ (tensor_hasDeriv h ht k)).congr hv (hv _ ht)

theorem tensor_equation (h : P₁.Limit ρ u₁) (hp : ∀ t ≥ 0, PositiveDensity (u₁ t))
    (hb : First b) (hs : 0 ≤ s) (ht : s ≤ t) (hl : Lip P₀ L) (hM : ∀ V, ‖P₀ V‖ ≤ M) :
    IntervalIntegrable (fun r => external (full b γ) (tensorPath u₁ (k+1) r) P₀) volume s t ∧
      expect (tensorPath u₁ k t) P₀ - expect (tensorPath u₁ k s) P₀ =
        ∫ r in s..t, external (full b γ) (tensorPath u₁ (k+1) r) P₀ := by
  let y := fun r => expect (tensorPath u₁ k r) P₀
  let g := fun r => external (full b γ) (tensorPath u₁ (k+1) r) P₀
  have hd (r : ℝ) (hr : 0 ≤ r) : HasDerivWithinAt y (g r) (Ici 0) r :=
    tensor_test_derivative h hr (hp _ hr) hb hl hM
  have hc : ContinuousOn y (Icc s t) :=
    (show ContinuousOn y (Ici 0) from fun r hr => (hd r hr).continuousWithinAt).mono
      fun _ hr => hs.trans hr.1
  have ha (r : ℝ) (hr : s < r) : HasDerivAt y (g r) r :=
    (hd r (hs.trans hr.le)).hasDerivAt (Ici_mem_nhds (hs.trans_lt hr))
  have hi : IntervalIntegrable g volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    have hm : AEStronglyMeasurable g (volume.restrict (Ioc s t)) := by
      refine (measurable_deriv y).aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact (ha _ hr.1).deriv
    refine (integrableOn_const (C := k*price b L (√(Fisher.information f₀)))
      measure_Ioc_lt_top.ne).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact external_bound (tensor_law h (hs.trans hr.1.le) _) hb P₁.soft hl
  exact ⟨hi,(intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hc
    (fun r hr => ha _ hr.1) hi).symm⟩

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
