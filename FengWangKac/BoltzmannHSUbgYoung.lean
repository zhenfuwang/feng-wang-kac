import FengWangKac.BoltzmannHSUbgFar

/-! # A far gradient estimate at the angular splitting radius -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
variable {a₀' a₁' q₀' q₁' : Velocity → ℝ} {V₁ : ℝ → Velocity → ℝ}
variable {χ : ℝ → ℝ → ℝ}
variable {A₁ : Velocity → ℝ}

open Fluctuation

variable {K₀ K₁ L₁ B₁ E₁ : ℝ}
variable {D₀ : Parameters γ κ n} {D₁ : ℕ → Parameters γ κ n}
variable {B₂ E₂ : ℝ → ℝ} {X₁ : ℕ → ℝ → ℝ}

theorem expectedReflection (hf : Expected volume f B) (w : Velocity) :
    Expected volume (fun z => f (w-z)) B := by
  refine ⟨(integrable_comp_sub_left _ w).mpr hf.integrable,?_⟩
  rw [integral_sub_left_eq_self]
  exact hf.le

def rimPower (q ρ : ℝ) (f : Velocity → ℝ) (w z : Velocity) :=
  rim ρ ‖z‖ (potential q f w z)

theorem rimPower_meas (hf : Measurable f) (w : Velocity) (q ρ : ℝ) :
    Measurable (rimPower q ρ f w) :=
  rim_meas _ measurable_id.norm ((measurable_id.norm.pow_const _).mul
    (hf.comp (measurable_const.sub measurable_id)))

theorem rimPower_nn (hf : Density f) (w z : Velocity) (q ρ : ℝ) :
    0 ≤ rimPower q ρ f w z :=
  rim_nn _ _ (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hf.nonneg _))

theorem rimPower_pre (hf : Density f) (hp : Expected volume (potential q f w) B)
    (hq : θ ≤ q) (hρ : 0 < ρ) :
    Expected volume (rimPower θ ρ f w) (ρ^(θ-q)*B) :=
  (hp.scale (Real.rpow_nonneg hρ.le _)).mono (rimPower_meas hf.measurable _ _ _)
    (fun _ => rimPower_nn hf _ _ _ _) (fun _ => rim_power hq hρ (norm_nonneg _) (hf.nonneg _))

theorem rimPower_compare (hf : Density f) (hg : Density g)
    (hp : Expected volume (rimPower θ ρ f w) B) (hθ : θ ≤ 0) (hρ : 0 < ρ) :
    Expected volume (rimPower θ ρ g w) (B+ρ^θ*velocityL1 g f) := by
  have hi := density_difference hg hf
  have hd : Expected volume (fun z => |g (w-z) - f (w-z)|) (velocityL1 g f) := expectedReflection hi w
  refine (hp.add (hd.scale (Real.rpow_nonneg hρ.le _))).mono
    (rimPower_meas hg.measurable _ _ _) (fun _ => rimPower_nn hg _ _ _ _) ?_
  intro z
  simp only [rimPower,potential,rim]
  split
  · rename_i h
    rw [← sub_le_iff_le_add',← mul_sub]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_nonneg (norm_nonneg _) _)).trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hρ h hθ) (abs_nonneg _))
  positivity

theorem young_slope (hf : LogSlice f c C a A L) (w : Velocity) (hx : 0 ≤ x)
    (hΛ : 0 < Λ) :
    x * Temporal.slope f w ≤ Λ * (4 * energyDensity (amplitude f) w) + Λ⁻¹*(x^2*f w) := by
  have hd : HasFDerivAt f (f w • fderiv ℝ (logDensity f) w) w := by
    have hh := (hf.logControl.diff w).hasFDerivAt.exp
    have hh' : (fun z => exp (logDensity f z)) = f :=
      funext fun z => Real.exp_log (hf.density.pos z)
    rwa [hh',congrFun hh' w] at hh
  rw [Temporal.slope,hd.fderiv,norm_smul,Real.norm_of_nonneg (hf.density.pos w).le,
    amplitude_energy hf]
  have hh := sq_nonneg (Λ*‖fderiv ℝ (logDensity f) w‖ - x)
  have hx' := mul_nonneg (mul_nonneg hΛ.le (norm_nonneg (fderiv ℝ (logDensity f) w))) hx
  apply (mul_le_mul_iff_right₀ hΛ).mp
  rw [mul_add,← mul_assoc Λ Λ⁻¹, mul_inv_cancel₀ hΛ.ne',one_mul]
  nlinarith only [mul_nonneg (hf.density.pos w).le hh,mul_nonneg (hf.density.pos w).le hx']

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
