import FengWangKac.LandauStageCylinder

/-! # A ceiling for every stopping level reached even halfway -/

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

theorem absolute_gradient (a : InitialBounds) :
    ∃ G > 0, ∀ {B T S : ℝ} {f : Velocity → ℝ} {Z : Extraction a B T f}
      (W : Run Z S), 1 ≤ B → ∀ t ∈ Icc 0 S, ∀ v,
        ‖gradient (W.u t) v‖ ≤ G*B*√B*bracket v^3 := by
  obtain ⟨C,hC,c,hc,ha⟩ := coefficients a
  obtain ⟨G,hG,hg⟩ := local_gradient_from 0 (a.L₀*a.L₁) le_rfl hC hc
  refine ⟨G,hG,?_⟩
  intro B T S f Z W hB t ht v
  exact hg B hB S (bracket v) (bracket_ge_one v) W.u W.σ
    (fun _ => W.density.absolute_gradient_bound
      (fun w => (le_abs_self _).trans (W.density.bounded w)))
    W.flow W.gradient_continuous (fun r hr _ w _ => W.ceiling r hr w)
    (fun r hr hrs => ha W r ⟨hr.le,hrs⟩) t ht.1 ht.2 v (norm_le_bracket v)

/-- A threshold is chosen after fixing the data and target time,
before any local solution or regularization has been chosen. -/
theorem half_ceiling (a : InitialBounds) (f : Velocity → ℝ) (ht : 0 < T) :
    ∃ A > 0, ∀ {B S : ℝ} {Z : Extraction a B T f} (W : Run Z S), 1 ≤ B →
      ∀ t ∈ Icc 0 S, ∀ x, B/2 ≤ W.u t x → B ≤ A := by
  obtain ⟨G,hG,hg⟩ := absolute_gradient a
  obtain ⟨M,hM,hm⟩ := moment_bound a f ht 14
  obtain ⟨A,hA,h⟩ := FisherCeiling.half_ceiling hG hM (hardy_pos a)
  refine ⟨A,hA,?_⟩
  intro B S Z W hB t hts x hx
  obtain ⟨hi,hj⟩ := W.hardy hts x
  exact h B hB (W.u t) (W.flow.nonneg t hts.1) (W.differentiable _ hts.1)
    (hg W hB t hts) (by decide : 13 ≤ 14) (W.power_int 14 hts.1) (hm W t hts) x hx hi hj

end Stage

end Landau

end FengWangKac
