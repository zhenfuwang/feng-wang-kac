import FengWangKac.BoltzmannGradientChaosPrice

/-! # The physical endpoint gradient potential from two Fisher estimates -/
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
open Continuation.PairLimit
namespace GradientChaos
variable {G₀ : Velocity → Velocity} {P₃ Q₃ Y₀ A₃ α₃ σ₀ : ℝ}
open Sharp.Sobolev
open TopologicalSpace

open Fisher.LocalCap.Nested.Endpoint PolynomialLimit WeightedEndpoint

def kernelValue (ν₀ : ℝ) (f : Velocity → ℝ) (w v : Velocity) :=
  ‖v-w‖^(-1-ν₀) * modulus f (canonical f) v

/-- The value on exceptional time slices will not enter the comparison. -/
def endpoint (ν₀ : ℝ) (f : Velocity → ℝ) :=
  ⨆ n : ℕ, ∫ v, kernelValue ν₀ f (denseSeq Velocity n) v

theorem endpoint_meas (hl : S.Limit φ u) (ν₀ : ℝ) :
    Measurable (fun t => endpoint ν₀ (u t)) := by
  apply Measurable.iSup
  intro n
  suffices hm : Measurable (fun p : ℝ × Velocity => kernelValue ν₀ (u p.1) (denseSeq Velocity n) p.2) from
    (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  exact (((measurable_snd.sub measurable_const).norm.pow_const _)).mul
    (hl.joint.sqrt.mul (canonical_meas hl.joint).norm)

theorem kernel_estimate (hν : 0 ≤ ν₀) (hf : Density f) (hg : SobolevSlice f (canonical f))
    (h₁ : Expected volume (WeightedEndpoint.gradientCost 0 (canonical f) w ν₀) B)
    (h₂ : Expected volume (Polynomial.potential 0 f w (2+ν₀)) B) :
    Expected volume (kernelValue ν₀ f w) (2*B) := by
  rw [two_mul]
  refine (h₁.add h₂).mono
    ((((measurable_id.sub measurable_const).norm.pow_const _)).mul (modulus_meas hf hg))
    (fun v => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (modulus_nn _ _ _)) ?_
  intro v
  simp only [kernelValue,modulus,WeightedEndpoint.gradientCost,Polynomial.potential,pow_zero,one_mul]
  rcases (norm_nonneg (v-w)).eq_or_lt with h|h
  · rw [← h]
    have ha : -1-ν₀ ≠ 0 := by linarith
    rw [Real.zero_rpow ha,zero_mul]
    have hv := hf.nonneg v
    positivity
  have hy : √(f v)*‖canonical f v‖ ≤
      ‖v-w‖*‖canonical f v‖^2 + ‖v-w‖⁻¹*f v := by
    apply (mul_le_mul_iff_right₀ h).mp
    rw [mul_add,← mul_assoc ‖v-w‖ ‖v-w‖⁻¹,mul_inv_cancel₀ h.ne',one_mul]
    nlinarith only [sq_nonneg (‖v-w‖ * ‖canonical f v‖ - √(f v)),
      Real.sq_sqrt (hf.nonneg v),hf.nonneg v,sq_nonneg (‖v-w‖ * ‖canonical f v‖)]
  refine (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ ‖v-w‖^(-1-ν₀))).trans_eq ?_
  rw [mul_add,← mul_assoc,← mul_assoc _ ‖v-w‖⁻¹,
    ← Real.rpow_add_one h.ne',← div_eq_mul_inv,← Real.rpow_sub_one h.ne',
    show -1-ν₀+1 = -ν₀ by ring,show -1-ν₀-1 = -(2+ν₀) by ring]
  ring

end GradientChaos
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
