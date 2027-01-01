import FengWangKac.BoltzmannGradientChaosMollify

/-! # Regularization of the physical distributional gradient -/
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

open ContinuousLinearMap
open scoped Convolution

/-- Norm of the distributional gradient from the Fisher representation. -/
def modulus (f : Velocity → ℝ) (G : Velocity → Velocity) (v : Velocity) :=
  √(f v) * ‖G v‖

theorem modulus_nn (f : Velocity → ℝ) (G : Velocity → Velocity) (v : Velocity) :
    0 ≤ modulus f G v := mul_nonneg (sqrt_nonneg _) (norm_nonneg _)

theorem modulus_meas (hf : Density f) (hg : SobolevSlice f G₀) :
    Measurable (modulus f G₀) := hf.measurable.sqrt.mul hg.measurable.norm

theorem modulus_int (hf : Density f) (hg : SobolevSlice f G₀) :
    Integrable (modulus f G₀) := hf.rootL2.integrable_mul hg.mem.norm

theorem regularized (hf : Density f) (hg : SobolevSlice f G₀) (n : ℕ) (x : Velocity) :
    Temporal.slope (approx n f) x ≤ approx n (modulus f G₀) x := by
  have hk := Sharp.Sobolev.regular n
  have hc := Sharp.Sobolev.compact n
  have h₁ : ContDiff ℝ 1 (Sharp.Sobolev.kernel n) := hk.of_le (by simp)
  have hd (p : Velocity) : fderiv ℝ (approx n f) x p =
      approx n (fun v => √(f v)*⟪G₀ v,p⟫_ℝ) x := by
    rw [approx,convolve_eq,(hc.hasFDerivAt_convolution_right _ hf.integrable.locallyIntegrable h₁ x).fderiv,
      convolution_precompR_apply _ hf.integrable.locallyIntegrable (hc.fderiv ℝ)
        (h₁.continuous_fderiv le_rfl)]
    exact (congrFun (convolve_eq (Bernstein.D p (Sharp.Sobolev.kernel n)) f).symm x).trans
      ((hg.density p).move hk hc x)
  have hh := (shift_smooth hk x).continuous
  have hi : Integrable (fun y => Sharp.Sobolev.kernel n (x-y) * modulus f G₀ y) :=
    (modulus_int hf hg).bdd_mul hh.aestronglyMeasurable
      ((shift_compact n x).exists_bound_of_continuous hh)
  have hn : 0 ≤ approx n (modulus f G₀) x :=
    integral_nonneg fun y => mul_nonneg (Sharp.Sobolev.nonneg _ _) (modulus_nn _ _ _)
  apply ContinuousLinearMap.opNorm_le_bound _ hn
  intro p
  rw [hd,approx,approx,convolve,convolve,← integral_mul_const]
  refine norm_integral_le_of_norm_le (hi.mul_const _) (ae_of_all _ fun y => ?_)
  dsimp only
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (Sharp.Sobolev.nonneg _ _),
    Real.norm_of_nonneg (sqrt_nonneg _),modulus,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (sqrt_nonneg _))
      (Sharp.Sobolev.nonneg _ _)

end GradientChaos
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
