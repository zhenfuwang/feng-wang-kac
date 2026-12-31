import FengWangKac.BoltzmannHSLqCenter

/-! # Smooth square-root gradients and compactly supported distributional tests -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



open Bernstein

theorem smooth_parts (hf : ContDiff ℝ 1 f) (hψ : ContDiff ℝ ∞ ψ)
    (hs : HasCompactSupport ψ) (p : Velocity) :
    (∫ v, Bernstein.D p ψ v * f v) = -∫ v, ψ v * fderiv ℝ f v p := by
  have h₁ := (hψ.continuous_fderiv (by simp)).clm_apply (continuous_const (y := p))
  have h₂ := (hf.continuous_fderiv le_rfl).clm_apply (continuous_const (y := p))
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    ((h₁.mul hf.continuous).integrable_of_hasCompactSupport ((hs.fderiv_apply ℝ p).mul_right))
    ((hψ.continuous.mul h₂).integrable_of_hasCompactSupport hs.mul_right)
    ((hψ.continuous.mul hf.continuous).integrable_of_hasCompactSupport hs.mul_right)
    (hψ.differentiable (by simp)) (hf.differentiable le_rfl)
  rw [hi,neg_neg]
  rfl

theorem half_square (hf : LogSlice f c C a A L) (v : Velocity) :
    ‖halfGradient f v‖^2 = 4 * energyDensity (amplitude f) v := by
  rw [halfGradient,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hf.density.pos _).le,
    Fisher.score_norm,amplitude_energy hf]
  ring

theorem half_integral (hf : LogSlice f c C a A L) :
    (∫ v, ‖halfGradient f v‖^2) = Fisher.information f := by
  simp_rw [half_square hf,integral_const_mul]
  rfl

theorem half_mem (hf : LogSlice f c C a A L) :
    MemLp (halfGradient f) 2 volume := by
  have hs : Measurable (logGradient f) :=
    (InnerProductSpace.toDual ℝ Velocity).symm.continuous.measurable.comp (measurable_fderiv _ _)
  apply (memLp_two_iff_integrable_sq_norm
    (hf.continuous.measurable.sqrt.smul hs).aestronglyMeasurable).mpr
  change Integrable (fun v => ‖halfGradient f v‖^2)
  simp_rw [half_square hf]
  exact (amplitude_energy_int hf).const_mul _

theorem half_derivative (hf : LogSlice f c C a A L) (v p : Velocity) :
    fderiv ℝ (amplitude f) v p = (1/2:ℝ)*⟪halfGradient f v,p⟫_ℝ := by
  have he : amplitude f = fun z => exp ((1/2)*logDensity f z) := by
    ext z
    rw [amplitude,sqrt_eq_rpow,Real.rpow_def_of_pos (hf.density.pos z),mul_comm]
    rfl
  have hd := (((hf.logControl.diff v).hasFDerivAt).const_mul (1/2 : ℝ)).exp
  have hu := congrFun he v
  have hv : ⟪logGradient f v,p⟫_ℝ = fderiv ℝ (logDensity f) v p :=
    InnerProductSpace.toDual_symm_apply
  rw [he,hd.fderiv,← hu,amplitude,halfGradient,real_inner_smul_left,hv]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem gradient_derivative (hf : LogSlice f c C a A L) (v p : Velocity) :
    fderiv ℝ f v p = √(f v)*⟪halfGradient f v,p⟫_ℝ := by
  have hv : ⟪logGradient f v,p⟫_ℝ = fderiv ℝ (logDensity f) v p :=
    InnerProductSpace.toDual_symm_apply
  rw [density_derivative hf.density.pos hf.logControl.diff,halfGradient,real_inner_smul_left,hv,
    ← mul_assoc,Real.mul_self_sqrt (hf.density.pos _).le]
  rfl

end Continuation.Viscosity
end FengWangKac.Boltzmann
