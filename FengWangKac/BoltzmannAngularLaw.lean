import FengWangKac.BoltzmannMaxwellPairDual
import FengWangKac.BoltzmannLaplaceMoment

/-! # The angular probability at a fixed axis for a cutoff Maxwell kernel -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p q : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open Sums
variable {P Q : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def angleDensity (b : Angular) (e σ : Direction) := b.mass⁻¹ * b (dot e σ)

def angleLaw (b : Angular) (e : Direction) :=
  surface.withDensity (fun σ => ENNReal.ofReal (angleDensity b e σ))

theorem measurable_angleDensity (b : Angular) (e : Direction) : Measurable (angleDensity b e) :=
  measurable_const.mul (b.measurable.comp (measurable_dot e))

theorem angleDensity_nonneg (hb : b.Cutoff) (e σ : Direction) : 0 ≤ angleDensity b e σ :=
  mul_nonneg (inv_pos.mpr hb.mass_pos).le (b.nonneg _)

theorem angleDensity_integrable (hb : b.Cutoff) (e : Direction) :
    Integrable (angleDensity b e) surface := (hb.integrable e).const_mul _

theorem angleDensity_mass (hb : b.Cutoff) (e : Direction) :
    (∫ σ, angleDensity b e σ ∂surface) = 1 := by
  unfold angleDensity
  rw [integral_const_mul,b.integral,inv_mul_cancel₀ hb.mass_pos.ne']

theorem angleLaw_prob (hb : b.Cutoff) (e : Direction) : IsProbabilityMeasure (angleLaw b e) := by
  refine ⟨?_⟩
  rw [angleLaw,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (angleDensity_integrable hb e)
      (ae_of_all _ (angleDensity_nonneg hb e)),angleDensity_mass hb,ENNReal.ofReal_one]

theorem integral_angleLaw (hb : b.Cutoff) (e : Direction) (φ : Direction → E) :
    (∫ σ, φ σ ∂angleLaw b e) = ∫ σ, angleDensity b e σ • φ σ ∂surface := by
  rw [angleLaw,integral_withDensity_eq_integral_toReal_smul₀
    (measurable_angleDensity b e).aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (angleDensity_nonneg hb _ _)]

theorem integrable_angleLaw (hb : b.Cutoff) (e : Direction) (φ : Direction → E) :
    Integrable φ (angleLaw b e) ↔ Integrable (fun σ => angleDensity b e σ • φ σ) surface := by
  rw [angleLaw,integrable_withDensity_iff_integrable_smul₀'
    (measurable_angleDensity b e).aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (angleDensity_nonneg hb _ _)]

theorem scaled_angleLaw (hb : b.Cutoff) (e : Direction) (φ : Direction → E) :
    b.mass • (∫ σ, φ σ ∂angleLaw b e) = ∫ σ, b (dot e σ) • φ σ ∂surface := by
  rw [integral_angleLaw hb,← integral_smul]
  simp only [angleDensity,smul_smul,← mul_assoc,mul_inv_cancel₀ hb.mass_pos.ne',one_mul]

end FengWangKac.Boltzmann
