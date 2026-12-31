import FengWangKac.BoltzmannCriticalKernel

/-! # Rescaling the radial majorant and truncating weighted densities -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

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
namespace Critical

def high (χ ρ L : ℝ) (f : Velocity → ℝ) :=
  {w : Velocity | L ≤ bracket w ^ 3 * f w}.indicator (weighted χ ρ f)

theorem high_nonneg (hf : PositiveDensity f) (χ ρ L : ℝ) (w : Velocity) :
    0 ≤ high χ ρ L f w :=
  indicator_nonneg (fun _ _ => weighted_nonneg hf _ _ _) _

theorem high_measurable (hf : Continuous f) (χ ρ L : ℝ) : Measurable (high χ ρ L f) := by
  unfold high weighted bracket
  exact Measurable.indicator (by fun_prop) (measurableSet_le measurable_const (by fun_prop))

theorem scaled_kernel (h : Balance γ ν₀ ρ) (hr : 0 < r) :
    Expected volume (fun z : Velocity => kernel γ ρ (r⁻¹ • z)) (r^3 * ∫ z, kernel γ ρ z) := by
  refine ⟨h.kernel_int.comp_smul (inv_ne_zero hr.ne'),?_⟩
  rw [Measure.integral_comp_smul_of_nonneg volume (kernel γ ρ) _ (hR := (inv_pos.mpr hr).le),
    smul_eq_mul]
  simp only [Velocity,finrank_euclideanSpace_fin,inv_pow,inv_inv,le_refl]

theorem Balance.rescale (h : Balance γ ν₀ ρ) (hr : 0 < r) (hx : 0 < X) (hm : X ≤ M)
    (z : Velocity) :
    ‖z‖ ^ γ * X ≤ M * r ^ γ * (kernel γ ρ (r⁻¹ • z) + (X/M)^ρ) := by
  have hp := hx.trans_le hm
  have hi := h.young (show X/M ∈ Icc (0:ℝ) 1 from
    ⟨by positivity,(div_le_one hp).mpr hm⟩) (r⁻¹ • z)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ M*r^γ))
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
    Real.mul_rpow (inv_nonneg.mpr hr.le) (norm_nonneg z),Real.inv_rpow hr.le]
  have : 0 < r^γ := by positivity
  field_simp

theorem neighbor (v z : Velocity) (hz : ‖z‖ < 1) : bracket v ≤ 2 * bracket (v-z) := by
  have hh := bracket_le_dist_add v (v-z)
  rw [sub_sub_cancel] at hh
  linarith [bracket_ge_one (v-z)]

theorem high_bound (hf : PositiveDensity f) (hM : 0 < M) (hχ : 0 ≤ χ) (ρ : ℝ)
    (hz : ‖z‖ < 1) (hh : L ≤ bracket (v-z)^3 * f (v-z)) :
    (f (v-z)/M)^ρ ≤ 2^χ/(M^ρ * bracket v^χ) * high χ ρ L f (v-z) := by
  have hv := bracket_pos v
  have hw := hf.pos (v-z)
  rw [high,indicator_of_mem (show v-z ∈ {w | L ≤ bracket w^3 * f w} from hh),
    weighted,Real.div_rpow hw.le hM.le,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have hi := Real.rpow_le_rpow hv.le (neighbor v z hz) hχ
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (bracket_pos _).le] at hi
  linarith only [mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ f (v-z)^ρ * M^ρ)]

end Critical
end Continuation
end FengWangKac.Boltzmann
