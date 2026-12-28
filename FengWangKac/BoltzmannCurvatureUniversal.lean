import FengWangKac.BoltzmannCurvatureFixed
import FengWangKac.BoltzmannFisherFolding
import FengWangKac.BoltzmannFrameSurface

/-! # The universal Imbert–Silvestre–Villani sphere inequality in dimension three -/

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

theorem orbit_formula (b : Angular) {P : Directions → ℝ} (hc : Continuous P)
    (hp : ∀ z, 0 ≤ P z) :
    Fisher.circle b P =
      ∫⁻ e, ∫⁻ d, ENNReal.ofReal (b (dot e d)) *
        ENNReal.ofReal (∫ U, P (rotated (e,d) U) ∂uniformFrame) ∂surface ∂surface := by
  have hm := (Fisher.measurable_weight b).mul hc.measurable.ennreal_ofReal
  unfold Fisher.circle Fisher.directions
  rw [surface_pair_average hm]
  refine lintegral_congr fun e => lintegral_congr fun d => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (rotated_int hc (e,d))
    (ae_of_all _ fun _ => hp _),← lintegral_const_mul _
    (show Measurable (fun U => ENNReal.ofReal (P (rotated (e,d) U))) from
      (hc.comp (rotated_cont (e,d))).measurable.ennreal_ofReal)]
  refine lintegral_congr fun U => ?_
  have hi : dot (rotate U e) (rotate U d) = dot e d := (frameMap U).inner_map_map _ _
  simp only [hi,rotated]

/-- The test is even, so its square root restricted to a great circle has period pi.
This yields the sharp sine cost using only the Fourier series of one variable. -/
theorem sphere_gap (b : Angular) : Fisher.SphereGap b 1 := by
  intro g hg he
  have hc (z) : 0 ≤ contrast g z := by unfold contrast Fisher.mismatch; positivity
  have hi (z) : 0 ≤ iterated g z := by unfold iterated; positivity
  rw [ENNReal.ofReal_one,one_mul,orbit_formula b (contrast_cont hg) hc,
    orbit_formula b (iterated_cont hg) hi]
  exact lintegral_mono fun e => lintegral_mono fun d =>
    mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (fixed hg he e d)) bot_le

end Curvature

end FengWangKac.Boltzmann
