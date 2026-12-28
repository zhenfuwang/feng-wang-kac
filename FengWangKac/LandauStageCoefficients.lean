import FengWangKac.LandauStageHardy
import FengWangKac.EntropyCoercivity

/-! # Joint ellipticity and coefficient bounds from initial parameters -/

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

theorem coefficients (a : InitialBounds) :
    ∃ C > 0, ∃ c > 0, ∀ {B T S : ℝ} {f : Velocity → ℝ} {Z : Extraction a B T f}
      (W : Run Z S), ∀ t ∈ Icc 0 S, Moment.Coefficients (W.u t) C c := by
  obtain ⟨c,hc,h⟩ := entropy_diffusion_lower (a.H₀ + log maxwellianScale + 3/2)
  refine ⟨_,FisherCoefficient.upper_pos (hardyConstant a),c,hc,?_⟩
  intro B T S f Z W t ht
  obtain ⟨_,_,_,_,hp⟩ := W.profile
  exact W.coefficients ht (h _ (hp t ht.1).toPositiveDensity (W.flow.slice _ ht.1)
    (W.energy ht) (W.entropy_integrable _ ht.1) (W.entropy ht) (W.data ht).landau_integrable)

end Stage

end Landau

end FengWangKac
