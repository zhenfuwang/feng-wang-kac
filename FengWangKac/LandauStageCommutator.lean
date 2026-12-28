import FengWangKac.LandauStageQuotient

/-! # Commuting two spatial derivatives with the local equation -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V S : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {σ₀ : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Stage
open Cut
variable {Z : Extraction a B T f}

namespace Flow

theorem ordered_equation (h : Flow S u σ)
    (ht : 0 < t) (hts : t ≤ S)
    (I : List Velocity) (v : Velocity) :
    deriv (fun s => orderedDerivative I (u s) v) t =
      orderedDerivative I (fun x => frameLaplacian (σ t x) (u t) x + 8 * π * u t x ^ 2) v := by
  rw [ordered_time_derivative h.smooth ht]
  simp_rw [h.equation t ht hts]

/-- Lemma 2.8 before expanding the commutator, for every ordered derivative. -/
theorem ordered_quotient (h : Flow S u σ)
    (ht : 0 < t) (hts : t ≤ S)
    (hp : ∀ x, 0 < u t x) (I : List Velocity) (v : Velocity) :
    higherOperator (σ t v) (8 * π * u t v)
      (fun s x => orderedDerivative I (u s) x ^ 2 / u s x) t v =
      -2 / u t v * frameQuadratic (σ t v) (higherTheta (u t) (orderedDerivative I (u t)) v) +
      2 / u t v * orderedDerivative I (u t) v *
        higherOperator (σ t v) (8 * π * u t v) (fun s => orderedDerivative I (u s)) t v := by
  have hc : ContDiff ℝ ∞ (orderedDerivative I (u t)) :=
    smooth_space (smooth_orderedDerivative h.smooth I) ht
  exact h.higher_quotient (g := fun s => orderedDerivative I (u s)) ht hts hp
    (hc.of_le (WithTop.coe_le_coe.mpr (show (1 + 1 : ℕ∞) ≤ ⊤ from le_top)))
    (ordered_time_diff h.smooth ht I v)

theorem second_commutator (h : Flow S u σ)
    (ht : 0 < t) (hts : t ≤ S)
    (ha : Higher.regular (entries (σ t))) (ha' : ∀ q, Higher.regular (partialEntries q (entries (σ t))))
    (p q v : Velocity) :
    higherOperator (σ t v) (8 * π * u t v) (fun s => D p (D q (u s))) t v =
      secondCommutator (σ t) (u t) p q v := by
  have he := h.ordered_equation ht hts [p,q] v
  simp only [orderedDerivative] at he
  have hf : ContDiff ℝ ∞ (u t) := smooth_space h.smooth ht
  rw [higherOperator, he, leibniz_second ha ha' hf]
  ring

theorem second_quotient (h : Flow S u σ)
    (ht : 0 < t) (hts : t ≤ S)
    (hp : ∀ x, 0 < u t x)
    (ha : Higher.regular (entries (σ t))) (ha' : ∀ q, Higher.regular (partialEntries q (entries (σ t))))
    (p q v : Velocity) :
    higherOperator (σ t v) (8 * π * u t v)
      (fun s x => D p (D q (u s)) x ^ 2 / u s x) t v =
      -2 / u t v * frameQuadratic (σ t v) (higherTheta (u t) (D p (D q (u t))) v) +
      2 / u t v * D p (D q (u t)) v * secondCommutator (σ t) (u t) p q v := by
  have he := h.ordered_quotient ht hts hp [p,q] v
  simp only [orderedDerivative] at he
  rwa [h.second_commutator ht hts ha ha'] at he

end Flow

end Stage

end Landau

end FengWangKac
