import FengWangKac.BoltzmannPowerWeightLower
import FengWangKac.BoltzmannPowerWeightCubic

/-! # All polynomial Fisher and cubic moments of a viscosity limit -/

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
namespace PolynomialLimit

open Fisher Fisher.PowerWeight
open Appendix.ClassicalUpgrade
variable {S : Scheme b γ f}
variable (j₀ : ℕ)

theorem cubic_scheme (S : Scheme b γ f) (T : ℝ) :
    ∃ B > (0:ℝ), ∀ n, ∀ t ∈ Icc 0 T,
      Expected volume (fun v => bracket v^j₀ * S.path n t v^3) B := by
  obtain ⟨B,hB,hb⟩ := weighted_info (2*j₀+1) S T
  obtain ⟨M,hM,hm⟩ := S.moments (2*(2*j₀+1+1))
  refine ⟨1+sobolevFactor^6*(B/2+(8*degree j₀^2)*M)^3,by positivity,?_⟩
  intro n t ht
  obtain ⟨_,_,_,_,_,hs⟩ := S.slice n ht.1
  have he := PowerWeight.cubic j₀ hs
  have hp := hs.continuous.measurable
  refine (he.mono (by unfold bracket; fun_prop)
    (fun v => mul_nonneg (pow_nonneg (bracket_pos _).le _)
      (pow_nonneg (hs.density.pos v).le _)) ?_).trans
    (le_trans ?_ (le_add_of_nonneg_left zero_le_one))
  · intro v
    rw [PowerWeight.weight_bracket,← pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (bracket_ge_one v) (by omega))
      (pow_nonneg (hs.density.pos v).le _)
  have hi := info_nonneg (2*j₀+1) (S.path n t)
  have hj := Relaxation.moment_nonneg hs.density (2*(2*j₀+1+1))
  have hk := hb n t ht
  have hl := hm n t ht.1
  gcongr

theorem cubic (h : S.Limit φ u) (T : ℝ) :
    ∃ B > (0:ℝ), ∀ t ∈ Icc 0 T,
      Expected volume (fun v => bracket v^j₀ * u t v^3) B := by
  obtain ⟨B,hB,hb⟩ := cubic_scheme j₀ S T
  refine ⟨B,hB,fun t ht => expected_limit (fun n => hb (φ n) t ht) ?_ ?_⟩
  · intro n v
    have := (S.positive (φ n) ht.1).pos v
    have := bracket_pos v
    positivity
  exact (h.pointwise t ht.1).mono fun _ hx => (hx.pow _).const_mul _

/-- The constants are uniform over all slices on a finite time interval.
This includes the possible singular times of the physical trajectory. -/
theorem uniform (h : S.Limit φ u) (T : ℝ) :
    ∃ B > (0:ℝ), ∀ t ∈ Icc 0 T,
      Expected volume (fun v => bracket v^j₀ * (‖canonical (u t) v‖^2 + u t v^3)) B := by
  obtain ⟨B,hB,h₁⟩ := fisher j₀ h T
  obtain ⟨M,hM,h₂⟩ := cubic j₀ h T
  refine ⟨B+M,by positivity,fun t ht => ?_⟩
  simp_rw [mul_add]
  exact (h₁ t ht).add (h₂ t ht)

end PolynomialLimit
end Continuation.Viscosity
end FengWangKac.Boltzmann
