import FengWangKac.BoltzmannHSLmAdd
import FengWangKac.BoltzmannAngularPowers

/-! # Raising the angular singularity while preserving the finite second moment -/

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



def boost (b : Angular) (d x : ℝ) := b x * (arccos x)^d

theorem boost_nonneg (b : Angular) (d x : ℝ) : 0 ≤ boost b d x :=
  mul_nonneg (b.nonneg _) (Real.rpow_nonneg (arccos_nonneg _) _)

theorem boost_meas (b : Angular) (d : ℝ) : Measurable (boost b d) :=
  b.measurable.mul (measurable_arccos.pow_const d)

private theorem boosted (b : Angular) (d : ℝ) :
    (∫⁻ σ, ENNReal.ofReal (secondWeight (boost b d) (dot pole σ)) ∂surface) =
      ∫⁻ s, ENNReal.ofReal (sin s ^ 2 * s^d) ∂angleMeasure b := by
  rw [angleMeasure_lintegral b (by fun_prop)]
  refine lintegral_congr (fun σ => ?_)
  have h := abs_le.mp (abs_dot pole σ)
  rw [sin_sq,cos_arccos h.1 h.2,← ENNReal.ofReal_mul (b.nonneg _),secondWeight,boost]
  congr 1
  ring

theorem boosted_int (hb : PowerAngles b β ν₀ (π/2) l D) (hd : ν₀ < 2 + d) :
    Integrable (fun σ => secondWeight (boost b d) (dot pole σ)) surface := by
  have hn (σ : Direction) : 0 ≤ secondWeight (boost b d) (dot pole σ) := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_dot pole σ) 2
    rw [sq_abs,one_pow] at h
    exact mul_nonneg (sub_nonneg.mpr h) (boost_nonneg b d _)
  have hm : Measurable (fun σ => secondWeight (boost b d) (dot pole σ)) :=
    (measurable_const.sub ((measurable_dot pole).pow_const 2)).mul
      ((boost_meas b d).comp (measurable_dot pole))
  refine ⟨hm.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hn),boosted]
  have hi : Integrable (fun s => sin s ^ 2 * s^d) (angleMeasure b) := by
    refine (hb.moment hd).mono' (by fun_prop) ?_
    filter_upwards [angleMeasure_range hb.folded] with s hs
    have hp : 0 ≤ sin s := (FoldAngle.sin_pos hs).le
    have hr := Real.rpow_nonneg hs.1.le d
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hr),
      Real.rpow_add hs.1,Real.rpow_two]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp (sin_le hs.1.le) 2) hr
  exact (hasFiniteIntegral_iff_ofReal ((angleMeasure_range hb.folded).mono fun s hs =>
    mul_nonneg (sq_nonneg (sin s)) (Real.rpow_nonneg hs.1.le d))).mp hi.2

theorem boost_pos (hb : PowerAngles b β ν₀ (π/2) l D) (hd : ν₀ < 2 + d) (he : d < 0) :
    0 < ∫ σ, secondWeight (boost b d) (dot pole σ) ∂surface := by
  have hp : 0 < (π/2)^d := by positivity
  refine lt_of_lt_of_le (mul_pos b.second_pos hp) ?_
  rw [← b.second_integral pole,← integral_mul_const]
  refine integral_mono ((b.second_integrable _).mul_const _) (boosted_int hb hd) ?_
  intro σ
  dsimp only
  have h : secondWeight (boost b d) (dot pole σ) =
      secondWeight b (dot pole σ) * (arccos (dot pole σ)) ^ d := by
    unfold secondWeight boost
    ring
  rw [h]
  by_cases hx : b (dot pole σ) = 0
  · simp [secondWeight,hx]
  have ht := hb.folded _ hx
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    (arccos_pos.mpr ht.2) (arccos_le_pi_div_two.mpr ht.1) he.le) (b.second_nonneg _ _)

def boostedLaw (hb : PowerAngles b β ν₀ (π/2) l D) (hd : ν₀ < 2 + d) (he : d < 0) :
    Angular where
  value := boost b d
  measurable := boost_meas _ _
  nonneg := boost_nonneg _ _
  positive := boost_pos hb hd he

end Continuation.Viscosity
end FengWangKac.Boltzmann
