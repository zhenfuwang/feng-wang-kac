import FengWangKac.LandauCutDamping

/-! # Diffusion frames for the damped coefficient without strict ellipticity -/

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
namespace Cut

open Walk
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {ι : Type*} [Fintype ι]

theorem coefficient (he : 0 < ε) (hs : Supported f R) (hf : Continuous f) (x : Velocity) :
    HasLandauCoefficient (damp ε f x) x := by
  intro p
  simpa only [kernel_eq,damp,mul_assoc] using bilinear_int he hs hf x p p

def Frame (ε : ℝ) (f : Velocity → ℝ) (x : Velocity) (S : DiffusionFrame) : Prop :=
  ∀ p, frameQuadratic S p = bilinear ε f x p p

theorem frame_exists (he : 0 < ε) (hf : Data R B f) (x : Velocity) :
    ∃ S : DiffusionFrame, Frame ε f x S := by
  have hn : ∀ᵐ w ∂volume, 0 ≤ damp ε f x w := ae_of_all _ fun w =>
    mul_nonneg (damping_range he (x-w)).1 (hf.nonneg w)
  obtain ⟨S,hS⟩ := exists_landau_frame hn (coefficient he hf.support hf.smooth.continuous x)
  refine ⟨S,fun p => ?_⟩
  rw [bilinear_eq]
  exact hS p

theorem Frame.damped (hS : Frame ε f x S) (p : Velocity) :
    frameQuadratic S p = landauQuadratic (damp ε f x) x p :=
  (hS p).trans (bilinear_eq ε f x p p)

theorem Frame.contract (hS : Frame ε f x S) (he : 0 < ε) (hf : Data R B f)
    (hg : ContDiff ℝ (1+1) g) :
    contraction ε f g x = frameLaplacian S g x := by
  rw [contraction_eq]
  exact (coefficient he hf.support hf.smooth.continuous x).contraction_eq hg hS.damped

theorem c2 (hf : ContDiff ℝ ∞ f) : ContDiff ℝ (1+1) f :=
  hf.of_le (WithTop.coe_le_coe.mpr (show (1+1 : ℕ∞) ≤ ⊤ from le_top))

theorem Frame.rhs_eq (hS : Frame ε f x S) (he : 0 < ε) (hf : Data (2*R) B f) :
    rhs ε R f x = bernsteinCutoff R x ^ 2 * (frameLaplacian S f x + 8*π*f x^2) := by
  rw [rhs,hS.contract he hf (c2 hf.smooth)]

end Cut

end Landau

end FengWangKac
