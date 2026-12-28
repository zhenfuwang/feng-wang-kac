import FengWangKac.LandauStageDivergence

/-! # Control of Fisher difference quotients by an integrable Gaussian -/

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

namespace Run
open FisherVariation
variable (W : Run Z S) {l G H : ℝ}

theorem slope_bound (ht : t ∈ Ioo 0 S) (hl : 0 < l) (hL : 0 < L)
    (hb : ∀ r ∈ Icc 0 S, GaussianProfile l L (W.u r) ∧ FluxBounds (W.u r) G H ∧ Differentiable ℝ (W.u r))
    (hs : s ∈ Ioo 0 S) (hne : s ≠ t) (v : Velocity) :
    ‖test (W.u s) (W.u t) v * slope (fun r => W.u r v) t s‖ ≤
      entropyEnvelope (6*H + G^2) (FisherVariation.scale l L G H) (2*(l/3)) v := by
  let D (r : ℝ) := velocityDivergence (landauMassFlux (W.u r)) v
  have hd (r : ℝ) (hr : r ∈ Ioo 0 S) :
      HasDerivWithinAt (fun r => W.u r v) (D r) (Ioo 0 S) r := by
    exact (W.divergence (Ioo_subset_Ioc_self hr) v).hasDerivWithinAt
  have he (r : ℝ) (hr : r ∈ Ioo 0 S) :
      ‖D r‖ ≤ FisherVariation.scale l L G H * exp (-(2*(l/3)) * ‖v‖^2) :=
    density_derivative_bound hl hL (hb r (Ioo_subset_Icc_self hr)).1 (hb r (Ioo_subset_Icc_self hr)).2.1 (hb r (Ioo_subset_Icc_self hr)).2.2 v
  have hq := (convex_Ioo 0 S).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd he ht hs
  have h₁ := test_bound (hb s (Ioo_subset_Icc_self hs)).2.1 (hb t (Ioo_subset_Icc_self ht)).2.1 v
  rw [norm_mul]
  refine mul_le_mul h₁ ?_ (norm_nonneg _) ((norm_nonneg _).trans h₁)
  rw [slope_def_field,norm_div,div_le_iff₀ (norm_sub_pos_iff.mpr hne)]
  exact hq

end Run

end Stage

end Landau

end FengWangKac
