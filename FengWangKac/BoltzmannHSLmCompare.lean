import FengWangKac.BoltzmannHSLmPrice

/-! # Transfer of the sphere estimate between angular laws -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



open Fisher (Directions contrast iterated)

def bill (g : Velocity → ℝ) : ℝ≥0∞ := ENNReal.ofReal (price g) * surface univ

private theorem average_price (b : Angular) (g : Velocity → ℝ) :
    (∫⁻ e, ∫⁻ d, ENNReal.ofReal (b (dot e d)) *
      ENNReal.ofReal (price g * (1 - dot e d ^ 2)) ∂surface ∂surface) =
      ENNReal.ofReal b.betaTwo * bill g := by
  have he (e : Direction) :
      (∫⁻ d, ENNReal.ofReal (b (dot e d)) *
        ENNReal.ofReal (price g * (1 - dot e d ^ 2)) ∂surface) =
        ENNReal.ofReal b.betaTwo * ENNReal.ofReal (price g) := by
    rw [← ENNReal.ofReal_mul b.second_pos.le,← b.second_integral e,
      ← integral_mul_const,ofReal_integral_eq_lintegral_ofReal
        ((b.second_integrable e).mul_const _)
        (ae_of_all _ fun d => mul_nonneg (b.second_nonneg e d) (price_nonneg g))]
    refine lintegral_congr (fun d => ?_)
    rw [← ENNReal.ofReal_mul (b.nonneg _),secondWeight]
    congr 1
    ring
  simp_rw [he]
  rw [lintegral_const,bill,mul_assoc]

theorem price_bounds (b : Angular) (hg : ContDiff ℝ 2 g) (he : ∀ v, g (-v) = g v) :
    Fisher.circle b (contrast g) ≤ ENNReal.ofReal b.betaTwo * bill g ∧
      ENNReal.ofReal b.betaTwo * bill g ≤ Fisher.circle b (iterated g) := by
  have hc (z) : 0 ≤ contrast g z := by unfold contrast Fisher.mismatch; positivity
  have hi (z) : 0 ≤ iterated g z := by unfold iterated; positivity
  rw [Curvature.orbit_formula b (Curvature.contrast_cont hg) hc,
    Curvature.orbit_formula b (Curvature.iterated_cont hg) hi,← average_price]
  exact ⟨lintegral_mono fun e => lintegral_mono fun d =>
    mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (at_separation hg he e d).1) bot_le,
    lintegral_mono fun e => lintegral_mono fun d =>
    mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (at_separation hg he e d).2) bot_le⟩

theorem transfer (b b₁ : Angular) (hg : ContDiff ℝ 2 g) (he : ∀ v, g (-v) = g v) :
    Fisher.circle b₁ (contrast g) ≤
      ENNReal.ofReal (b₁.betaTwo / b.betaTwo) * Fisher.circle b (iterated g) := by
  refine (price_bounds b₁ hg he).1.trans (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (price_bounds b hg he).2 bot_le))
  rw [← mul_assoc,← ENNReal.ofReal_mul (div_nonneg b₁.second_pos.le b.second_pos.le),
    div_mul_cancel₀ _ b.second_pos.ne']

end Continuation.Viscosity
end FengWangKac.Boltzmann
