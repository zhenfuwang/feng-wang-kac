import FengWangKac.SmoothParticleTest
import FengWangKac.KacEntropyYoungWeight
import FengWangKac.KacScoreLocalization
import FengWangKac.IMSDissipation
import FengWangKac.MollifiedScore

/-!
# The score of a smooth density with both cutoffs

The energy multiplier contributes a radial term. The squared spatial
cutoff contributes an error estimated by its own collision form.
-/

noncomputable section
open MeasureTheory Real
open scoped ContDiff

namespace FengWangKac.SmoothParticle

variable {N : ℕ} {u ρ : Configuration N → ℝ} {ψ : ℝ → ℝ} {p : ℝ}

def field (u : Configuration N → ℝ) (V : Configuration N) (i : Fin N) : Velocity :=
  particleGradient (fun W => log (u W)) i V

def score (ψ : ℝ → ℝ) (ρ u : Configuration N → ℝ) :=
  localizedScore (ψ ∘ energy) (imsScore ρ (field u))

theorem field_mul (hu : Differentiable ℝ u) (hp : ∀ V, 0 < u V)
    (V : Configuration N) (i : Fin N) :
    u V • field u V i = particleGradient u i V := by
  rw [field,particleGradient_log (hu V) (hp V).ne',smul_smul,mul_inv_cancel₀ (hp V).ne',one_smul]

theorem square_mul (hu : Differentiable ℝ u) (hp : ∀ V, 0 < u V)
    (hr : Differentiable ℝ ρ) (V : Configuration N) (i : Fin N) :
    (ρ ^ 2 * u) V • imsScore ρ (field u) V i = particleGradient (ρ ^ 2 * u) i V := by
  rw [particleGradient_mul ((hr.pow 2) V) (hu V),Pi.mul_apply,Pi.pow_apply,mul_comm,mul_smul,
    imsScore_square,smul_add,smul_comm (u V) (ρ V ^ 2),field_mul hu hp]
  rw [show ρ ^ 2 = ρ * ρ by ring,ims_particleGradient_square hr]

theorem score_mul (hu : Differentiable ℝ u) (hp : ∀ V, 0 < u V)
    (hr : Differentiable ℝ ρ) (hψ : Differentiable ℝ ψ)
    (hn : ∀ x, 0 ≤ x → 0 ≤ ψ x) (p : ℝ) (V : Configuration N) (i : Fin N) :
    localizedDensity ((ψ ∘ energy) * ρ ^ 2) u p V • score ψ ρ u V i =
      particleGradient (localizedDensity ((ψ ∘ energy) * ρ ^ 2) u p) i V := by
  let g := ρ ^ 2 * u
  have hg : Differentiable ℝ g := (hr.pow 2).mul hu
  have hc := hψ.comp ((contDiff_energy (N := N)).differentiable (by simp))
  have he : localizedDensity ((ψ ∘ energy) * ρ ^ 2) u p =
      (fun _ => p⁻¹) * ((ψ ∘ energy) * g) := by
    funext W
    simp only [localizedDensity,Pi.mul_apply,g,div_eq_inv_mul,mul_assoc]
  have hn' (W : Configuration N) : 0 ≤ (ψ ∘ energy) W :=
    hn _ ((Nat.cast_nonneg _).trans (energy_ge_count W))
  have hz : particleGradient (fun _ : Configuration N => p⁻¹) i V = 0 := by
    simp [particleGradient,gradient]
  rw [he,particleGradient_mul (differentiableAt_const _) ((hc.mul hg) V),hz,smul_zero,add_zero,
    particleGradient_mul (hc V) (hg V),Pi.mul_apply,Pi.mul_apply,mul_smul,mul_comm ((ψ ∘ energy) V),
    mul_smul,score,localizedScore_mul hn',smul_add,smul_comm (g V) ((ψ ∘ energy) V)]
  exact congrArg (fun y => p⁻¹ • ((ψ ∘ energy) V • y + g V • particleGradient (ψ ∘ energy) i V))
    (square_mul hu hp hr V i)

theorem score_cost (hψ : Differentiable ℝ ψ) (ρ u : Configuration N → ℝ)
    (p : ℝ) (V : Configuration N) :
    dissipationDensity (localizedDensity ((ψ ∘ energy) * ρ ^ 2) u p) (score ψ ρ u) V =
      ψ (energy V) * dissipationDensity (ρ ^ 2 * u) (imsScore ρ (field u)) V / p := by
  rw [← dissipationDensity_localized hψ,score]
  have he : localizedDensity ((ψ ∘ energy) * ρ ^ 2) u p =
      localizedDensity (ψ ∘ energy) (ρ ^ 2 * u) p := by
    funext W
    simp [localizedDensity,mul_assoc]
  rw [he]

end FengWangKac.SmoothParticle
