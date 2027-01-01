import FengWangKac.BoltzmannSharpPeakVariation
import FengWangKac.BoltzmannSharpGapPacking
import FengWangKac.BoltzmannFullRangeSolution

/-! # Uniform control of the all-center density potential by a weighted supremum -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace SharpPeak.Physical
open Fisher.LocalCap Nested.Endpoint.Polynomial
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
open Peaks Smoothing
open Appendix.Regularized hiding height
variable {F B₀ : ℝ → ℝ}
open Appendix.ClassicalUpgrade Appendix.ClassicalUpgrade.HigherOrder
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
variable {Z₀ Z₁ : ℝ → ℝ} {E₀ : Set ℝ} {a₀ a₁ a₂ d₁ V₀ A₀ : ℝ}
variable {ξ : Velocity} {m₁ : ℕ}

theorem kernel (hγ : VerySoft γ) (x : Velocity) :
    Decay.tail 4 w*‖w-x‖^γ ≤ Decay.radial 4 γ x w := by
  rw [Decay.radial,norm_sub_rev]
  have hw := (Decay.tail_pos 4 w).le
  by_cases hn : ‖x-w‖ < 1
  · rw [localPower,indicator_of_mem (show ‖x-w‖ ∈ Iio (1:ℝ) from hn)]
    exact (mul_le_of_le_one_left (by positivity) (Decay.tail_one 4 w)).trans
      (le_add_of_nonneg_left hw)
  exact (mul_le_of_le_one_right hw (Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_gt hn)
    (hγ.2.trans (by norm_num)))).trans (le_add_of_nonneg_right (localPower_nonneg _ _))

theorem estimate (hγ : VerySoft (-α)) (hM : 0 ≤ M) (hm : Measurable f)
    (hf : Size (i+4) M f) (v : Velocity) :
    Expected volume (fun w => ‖potential i f v α w‖) (M*Decay.mass 4 (-α)) := by
  refine ((Decay.radial_int (le_refl 4) hγ v).scale hM).mono
    (potential_meas _ hm v α).norm (fun _ => norm_nonneg _) ?_
  intro w
  have hp := bracket_pos w
  rw [Nested.Endpoint.Polynomial.potential,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hp.le i),
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hf w)
    (pow_nonneg hp.le i)) (by positivity)).trans ?_
  have he : bracket w^i*(M*Decay.tail (i+4) w) = M*Decay.tail 4 w := by
    rw [Decay.tail,Decay.tail,pow_add]
    field_simp
  rw [he,mul_assoc]
  exact mul_le_mul_of_nonneg_left (kernel hγ v) hM

def value (i : ℕ) (α : ℝ) (f : Velocity → ℝ) (v : Velocity) := ∫ w, potential i f v α w

def peak (i : ℕ) (α : ℝ) (f : Velocity → ℝ) := ⨆ v, value i α f v

theorem value_le (hγ : VerySoft (-α)) (hM : 0 ≤ M) (hm : Measurable f)
    (hf : Size (i+4) M f) (v : Velocity) : value i α f v ≤ peak i α f := by
  refine le_ciSup (f := value i α f) ⟨M*Decay.mass 4 (-α),?_⟩ v
  rintro _ ⟨w,rfl⟩
  exact (le_abs_self _).trans ((norm_integral_le_integral_norm _).trans
    (estimate hγ hM hm hf w).le)

end SharpPeak.Physical
end FengWangKac.Boltzmann.Continuation.Partial
