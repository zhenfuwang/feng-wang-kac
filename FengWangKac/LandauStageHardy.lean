import FengWangKac.LandauStageEntropy
import FengWangKac.FisherCeilingLocal
import FengWangKac.LocalLandauFiniteAction

/-! # Threshold-independent inverse-square and Coulomb bounds -/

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

def hardyConstant (a : InitialBounds) := |a.I₀|+1

theorem hardy_pos (a : InitialBounds) : 0 < hardyConstant a := by
  unfold hardyConstant
  positivity

namespace Run
variable (W : Run Z S)

theorem hardy (ht : t ∈ Icc 0 S) (y : Velocity) :
    Integrable (fun w => (‖w-y‖ ^ 2)⁻¹ * W.u t w) ∧
      (∫ w, (‖w-y‖ ^ 2)⁻¹ * W.u t w) ≤ hardyConstant a := by
  have hi := Integrable.of_integral_ne_zero ((W.mass t ht.1).trans_ne one_ne_zero)
  exact fisher_hardy (W.differentiable _ ht.1) (W.flow.pos t ht.1) hi (W.fisher_int ht)
    ((W.fisher ht).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))) y

theorem data (ht : t ∈ Icc 0 S) : FiniteCeiling.Data (W.u t) (hardyConstant a) :=
  ⟨W.flow.slice _ ht.1,W.flow.nonneg _ ht.1,W.mass _ ht.1,W.hardy ht⟩

theorem coefficients (ht : t ∈ Icc 0 S)
    (hl : ∀ v p, c / bracket v ^ 3 * ‖p‖ ^ 2 ≤ landauQuadratic (W.u t) v p) :
    Moment.Coefficients (W.u t) (FisherCoefficient.upper (hardyConstant a)) c := by
  obtain ⟨d,hd,L,hL,hp⟩ := W.profile
  have hw := (hp t ht.1).fluxWeight hd hL
  have hx (p : Velocity) := FisherCoefficient.estimates (W.flow.nonneg _ ht.1) (W.mass t ht.1)
    (W.hardy ht) p (fun v => hw.landau_hasFDerivAt v p)
  exact ⟨fun p => (hx p).1,hl,fun v p => ((hx p).2 v).1,fun v p => ((hx p).2 v).2⟩

end Run

end Stage

end Landau

end FengWangKac
