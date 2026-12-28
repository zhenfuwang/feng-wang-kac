import FengWangKac.LandauWalkMean

/-! # The norm of the averaged jet and the order interval of its values -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Walk

variable {W : Field} {F G : Params → ℝ} {θ : Params}
variable {μ : Measure Velocity} {g₀ g₁ : Velocity → Velocity → ℝ}

theorem Family.bundle_joint (h : Family g₀) (n : ℕ) :
    Continuous (fun z : Velocity × Velocity => bundle n (g₀ z.1) z.2) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Index n => ℝ)).symm.continuous.comp
    (continuous_pi fun I => h.joint I.val)

theorem Family.bundle_mean (h : Family g₀) (ρ : Law R) (n : ℕ) (x : Velocity) :
    bundle n (mean ρ g₀) x = ∫ w, bundle n (g₀ w) x ∂ρ.measure := by
  have hi : Integrable (fun w => bundle n (g₀ w) x) ρ.measure :=
    ρ.integrable ((h.bundle_joint n).comp (continuous_id.prodMk continuous_const))
  ext I
  rw [bundle_apply,h.word_mean]
  exact (EuclideanSpace.proj (𝕜 := ℝ) I).integral_comp_comm hi

theorem Family.mean_bound (h : Family g₀) (ρ : Law R)
    (hb : ∀ w, ‖w‖ ≤ R → ‖bundle n (g₀ w) x‖ ≤ M) :
    ‖bundle n (mean ρ g₀) x‖ ≤ M := by
  rw [h.bundle_mean]
  have hi : ∀ᵐ w ∂ρ.measure, ‖bundle n (g₀ w) x‖ ≤ M :=
    ρ.bound.mono fun w hw => hb w hw
  simpa using norm_integral_le_of_norm_le_const hi

theorem Family.interval (h : Family g₀) (ρ : Law R)
    (hb : ∀ w, ‖w‖ ≤ R → g₀ w x ∈ Icc A B) : mean ρ g₀ x ∈ Icc A B := by
  have hi := h.integrable ρ x
  constructor
  · simpa [mean] using integral_mono_ae (integrable_const A) hi
      (ρ.bound.mono fun w hw => (hb w hw).1)
  simpa [mean] using integral_mono_ae hi (integrable_const B)
    (ρ.bound.mono fun w hw => (hb w hw).2)

end Walk

end Landau

end FengWangKac
