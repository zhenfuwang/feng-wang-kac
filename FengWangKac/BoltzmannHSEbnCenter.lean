import FengWangKac.BoltzmannHSEbnOsc

/-! # Balanced ring averages subtracting the common cone baseline -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior


namespace Bootstrap
def centered (f : Velocity → ℝ) (x : Velocity) (r t C : ℝ) (z : Velocity) :=
  bump ‖z‖ * (sample (cone r) f (x-t • z) - C)

theorem centered_int (hf : Density f) (hr : 0 < r) (x : Velocity) (t C : ℝ) :
    Integrable (centered f x r t C) := by
  simp_rw [show centered f x r t C =
      (fun z => bump ‖z‖ * sample (cone r) f (x-t • z)) -
        (fun z : Velocity => bump ‖z‖ * C) by ext z; rw [centered,Pi.sub_apply,mul_sub]]
  exact (smooth_int hf (probe_cone hr) x t).sub (ring_int.mul_const C)

theorem centered_eq (hf : Density f) (hr : 0 < r) (x : Velocity) (t C : ℝ) :
    (∫ z, centered f x r t C z) = smoothed (cone r) f x t - ringMass*C := by
  rw [smoothed,ringMass,← integral_mul_const,
    ← integral_sub (smooth_int hf (probe_cone hr) _ _) (ring_int.mul_const _)]
  apply integral_congr_ae
  filter_upwards with z
  rw [centered,mul_sub]

theorem centered_sub (ht : 0 < t) (x h z : Velocity) (r C : ℝ) (f : Velocity → ℝ) :
    centered f x r t C z - centered f (x+h) r t C (z+t⁻¹ • h) =
      (bump ‖z‖ - bump ‖z+t⁻¹ • h‖) * (sample (cone r) f (x-t • z) - C) := by
  rw [centered,centered,smul_add,smul_inv_smul₀ ht.ne',
    show x+h-(t • z+h)=x-t • z by abel,sub_mul]

theorem bump_shift_zero (hr : 0 < r) (hK : 1 ≤ K) (ht : K*r/4 ≤ t)
    (hh : ‖h‖ ≤ r) (hz : 6 ≤ ‖z‖) :
    bump ‖z‖ - bump ‖z+t⁻¹ • h‖ = 0 := by
  have ht' : 0 < t := by linarith [le_mul_of_one_le_left hr.le hK]
  have hs : ‖t⁻¹ • h‖ ≤ 4 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht'.le),inv_mul_eq_div,
      div_le_iff₀ ht']
    linarith [le_mul_of_one_le_left hr.le hK]
  have hv : 2 ≤ ‖z+t⁻¹ • h‖ := by linarith [norm_sub_le_norm_add z (t⁻¹ • h)]
  have hu : ∀ y : Velocity, 2 ≤ ‖y‖ → bump ‖y‖ = 0 :=
    fun _ h₀ => by_contra fun hn => not_lt.mpr h₀ (bump_pos hn).2
  rw [hu z (by linarith),hu _ hv,sub_zero]

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
