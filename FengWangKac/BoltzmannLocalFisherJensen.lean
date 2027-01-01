import FengWangKac.BoltzmannLocalFisherWeakGlobal
import FengWangKac.BoltzmannGradientChaosDerivative

/-! # Mollification of a weak square root controls the local gradient energy -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
namespace LocalFisher
open LocalMass.Interior CriticalBand Sharp.Rosenthal Appendix.Regularized
open RibbonPatch LossWindow Superlevel
variable {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
open Sharp.Sobolev Comparison.GradientChaos
variable {G₃ : Velocity → Velocity}

open ContinuousLinearMap
open scoped Convolution

def field (G₃ : Velocity → Velocity) (x : Velocity) := ‖G₃ x‖^2

theorem field_int (hg : SobolevSlice f G₃) : Integrable (field G₃) := by
  exact (memLp_two_iff_integrable_sq hg.measurable.norm.aestronglyMeasurable).mp hg.mem.norm

theorem smooth_root (hf : Density f) (n : ℕ) : ContDiff ℝ 1 (approx n (amplitude f)) := by
  rw [approx,convolve_eq]
  exact (Sharp.Sobolev.compact n).contDiff_convolution_right _
    (hf.rootL2.locallyIntegrable (by norm_num)) ((Sharp.Sobolev.regular n).of_le (by simp))

theorem root_derivative (hf : Density f) (hg : SobolevSlice f G₃) (n : ℕ) (x p : Velocity) :
    fderiv ℝ (approx n (amplitude f)) x p =
      approx n (fun v => (1/2:ℝ)*⟪G₃ v,p⟫_ℝ) x := by
  have hk := Sharp.Sobolev.regular n
  have hc := Sharp.Sobolev.compact n
  have h₁ : ContDiff ℝ 1 (Sharp.Sobolev.kernel n) := hk.of_le (by simp)
  have hi := hf.rootL2.locallyIntegrable (by norm_num)
  rw [approx,convolve_eq,(hc.hasFDerivAt_convolution_right _ hi h₁ x).fderiv,
    convolution_precompR_apply _ hi (hc.fderiv ℝ) (h₁.continuous_fderiv le_rfl)]
  exact (congrFun (convolve_eq (Bernstein.D p (Sharp.Sobolev.kernel n)) (amplitude f)).symm x).trans
    ((hg.root p).move hk hc x)

theorem averaged_field (hf : Density f) (hg : SobolevSlice f G₃) (n : ℕ) (x : Velocity) :
    energyDensity (approx n (amplitude f)) x ≤ approx n (field G₃) x := by
  have ha := (shift_smooth (Sharp.Sobolev.regular n) x).continuous
  have hb := shift_compact n x
  let k := Sharp.Sobolev.shift (Sharp.Sobolev.kernel n) x
  have hk (v) : 0 ≤ k v := Sharp.Sobolev.nonneg _ _
  have hi : Integrable (fun v => k v * field G₃ v) :=
    (field_int hg).locallyIntegrable.integrable_smul_left_of_hasCompactSupport ha hb
  have he : 0 ≤ approx n (field G₃) x :=
    integral_nonneg fun v => mul_nonneg (hk v) (sq_nonneg _)
  rw [energyDensity,← Real.le_sqrt (norm_nonneg _) he]
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (sqrt_nonneg _) fun p hp => ?_
  rw [root_derivative hf hg,Real.norm_eq_abs,Real.le_sqrt (abs_nonneg _) he,sq_abs]
  let g := fun v => (1/2:ℝ)*⟪G₃ v,p⟫_ℝ
  let m := approx n g x
  have h₁ : Integrable (fun v => k v*g v) :=
    (hg.root p).1.integrable_smul_left_of_hasCompactSupport ha hb
  have h₂ : Integrable k := ha.integrable_of_hasCompactSupport hb
  have hu (v) : g v ^ 2 ≤ field G₃ v := by
    have hh := norm_inner_le_norm (𝕜 := ℝ) (G₃ v) p
    rw [hp,mul_one,Real.norm_eq_abs] at hh
    exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]
                           unfold g
                           rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
                           linarith [abs_nonneg ⟪G₃ v,p⟫_ℝ])
  have hw := integral_mono ((h₁.const_mul (2*m)).sub (h₂.mul_const (m^2))) hi
    (fun v => show 2*m*(k v*g v) - k v*m^2 ≤ k v*field G₃ v by
      linarith only [mul_le_mul_of_nonneg_left (hu v) (hk v),
        mul_nonneg (hk v) (sq_nonneg (g v-m))])
  simp only [Pi.sub_apply] at hw
  rw [integral_sub (h₁.const_mul _) (h₂.mul_const _),integral_const_mul,integral_mul_const,
    show (∫ v, k v) = 1 from shift_mass n x] at hw
  change 2*m*m-1*m^2 ≤ approx n (field G₃) x at hw
  change m^2 ≤ approx n (field G₃) x
  linarith only [hw]

end LocalFisher
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
