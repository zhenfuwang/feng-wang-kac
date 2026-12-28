import FengWangKac.BoltzmannCurvatureTerms

/-! # A sharp comparison at every fixed separation of two directions -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Curvature
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Appendix.Regularized Appendix.Regularized.Transport Higher

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}
variable {U₀ V₀ : Frame} {F₀ : Velocity → Velocity → ℝ} {d₁ d₂ : Direction} {i : Fin 3}

open Fisher (Directions contrast iterated)

def rotated (z : Directions) (U : Frame) := (rotate U z.1,rotate U z.2)

theorem rotated_cont (z : Directions) : Continuous (rotated z) :=
  (rotate_continuous.comp (continuous_id.prodMk continuous_const)).prodMk
    (rotate_continuous.comp (continuous_id.prodMk continuous_const))

theorem rotated_int {P : Directions → ℝ} (hp : Continuous P) (z : Directions) :
    Integrable (fun U => P (rotated z U)) uniformFrame :=
  (hp.comp (rotated_cont z)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem jump_int (hg : ContDiff ℝ 2 g) (e d : Direction) :
    Integrable (fun U => jump g (frameMap U e) (frameMap U d)) uniformFrame := by
  have he (x : Direction) : Continuous (fun U => frameMap U x) :=
    frame_apply_continuous.comp (continuous_id.prodMk continuous_const)
  exact ((jump_cont hg).comp ((he e).prodMk (he d))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem same_angle (F : Velocity → Velocity → ℝ) (e d : Direction) :
    mean F pole (Boltzmann.circle (arccos (dot e d))) = mean F e d :=
  frame_integral ((unit_norm pole).trans (unit_norm e).symm)
    ((circle_norm _).trans (unit_norm d).symm) (dot_meridian_angle e d) F

theorem fixed (hg : ContDiff ℝ 2 g) (he : ∀ v, g (-v) = g v) (e d : Direction) :
    (∫ U, contrast g (rotated (e,d) U) ∂uniformFrame) ≤
      ∫ U, iterated g (rotated (e,d) U) ∂uniformFrame := by
  have hi := integral_mono (rotated_int (contrast_cont hg) (e,d))
    ((jump_int hg e d).const_mul 2) (fun U => contrast_bound g (rotate U e) (rotate U d))
  rw [integral_const_mul] at hi
  have hp (x y : Direction) :
      Integrable (fun U => projected g (frameMap U x) (frameMap U y)) uniformFrame :=
    rotated_int (projected_cont hg) (x,y)
  have hh := integral_mono ((hp e d).add'' (hp d e))
    ((rotated_int (iterated_cont hg) (e,d)).const_mul 4)
    (fun U => iterated_bound g (rotate U e) (rotate U d))
  rw [integral_add (hp e d) (hp d e),integral_const_mul] at hh
  have hsym : mean (projected g) e d = mean (projected g) d e :=
    frame_integral ((unit_norm e).trans (unit_norm d).symm)
      ((unit_norm d).trans (unit_norm e).symm) (real_inner_comm _ _) _
  have h := jump_bound hg he (arccos (dot e d))
  rw [same_angle,same_angle] at h
  unfold mean at h hsym
  linarith only [hi,hh,hsym,h]

end Curvature

end FengWangKac.Boltzmann
