import FengWangKac.BoltzmannUniformScoreMaximum
import FengWangKac.BoltzmannPowerWeightUniform

/-! # Global polynomial Fisher and cubic estimates for every viscosity limit -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace UniformScore
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade hiding sample
open EndpointStrip
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {j k : ℕ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}
variable {e e' σ : Direction} {L₀ V W : Frame} {H₀ : Velocity → ℝ}
open Fisher Fisher.LocalCap Appendix.Regularized Appendix.Regularized.Transport
open Spatial
variable {d₀ c₀ C₀ a₀ A₀ L₁ X₀ R₀ ρ₀ α₁ β₁ : ℝ} {ξ ζ : Velocity} {j₀ : ℕ}

open Fisher.PowerWeight PolynomialLimit
variable (j₀ : ℕ)

theorem fisher (h : S.Limit φ u) (hb₀ : PowerAngles b β ν₀ (π/2) l D) :
    ∃ B > (0:ℝ), ∀ t ≥ 0,
      Expected volume (fun v => bracket v^j₀ * ‖canonical (u t) v‖^2) B := by
  obtain ⟨B,hB,hb⟩ := uniform j₀ S hb₀
  refine ⟨B,hB,fun t ht => ?_⟩
  have hh := (information_lsc j₀ h ht).trans (liminf_le_of_frequently_le
    (Frequently.of_forall fun n => ENNReal.ofReal_le_ofReal (hb (φ n) t ht)))
  have hg := (h.canonical_slice ht).measurable
  have hm : Measurable (PolynomialLimit.multiplier j₀ • canonical (u t)) := (PolynomialLimit.measurable j₀).smul hg
  refine (WeightedLimit.expected_square hm hB.le hh).mono
    (by unfold bracket; fun_prop) (fun v => mul_nonneg
      (pow_nonneg (bracket_pos v).le _) (sq_nonneg _)) (fun v => ?_)
  rw [PolynomialLimit.identity]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (bracket_ge_one v) (by omega)) (sq_nonneg _)

theorem cubic_scheme (S : Scheme b γ f) (hb₀ : PowerAngles b β ν₀ (π/2) l D) :
    ∃ B > (0:ℝ), ∀ n, ∀ t ≥ 0,
      Expected volume (fun v => bracket v^j₀ * S.path n t v^3) B := by
  obtain ⟨B,hB,hb⟩ := uniform (2*j₀+1) S hb₀
  obtain ⟨M,hM,hm⟩ := S.moments (2*(2*j₀+1+1))
  refine ⟨1+sobolevFactor^6*(B/2+(8*degree j₀^2)*M)^3,by positivity,?_⟩
  intro n t ht
  obtain ⟨_,_,_,_,_,hs⟩ := S.slice n ht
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
  have hl := hm n t ht
  gcongr

theorem cubic (h : S.Limit φ u) (hb₀ : PowerAngles b β ν₀ (π/2) l D) :
    ∃ B > (0:ℝ), ∀ t ≥ 0,
      Expected volume (fun v => bracket v^j₀ * u t v^3) B := by
  obtain ⟨B,hB,hb⟩ := cubic_scheme j₀ S hb₀
  refine ⟨B,hB,fun t ht => expected_limit (fun n => hb (φ n) t ht) ?_ ?_⟩
  · intro n v
    have := (S.positive (φ n) ht).pos v
    have := bracket_pos v
    positivity
  exact (h.pointwise t ht).mono fun _ hx => (hx.pow _).const_mul _

/-- The constants are uniform over all slices on the entire nonnegative half-line.
This includes the possible singular times of the physical trajectory. -/
theorem global (h : S.Limit φ u) (hb₀ : PowerAngles b β ν₀ (π/2) l D) :
    ∃ B > (0:ℝ), ∀ t ≥ 0,
      Expected volume (fun v => bracket v^j₀ * (‖canonical (u t) v‖^2 + u t v^3)) B := by
  obtain ⟨B,hB,h₁⟩ := fisher j₀ h hb₀
  obtain ⟨M,hM,h₂⟩ := cubic j₀ h hb₀
  refine ⟨B+M,by positivity,fun t ht => ?_⟩
  simp_rw [mul_add]
  exact (h₁ t ht).add (h₂ t ht)

end UniformScore
end FengWangKac.Boltzmann.Continuation.Viscosity
