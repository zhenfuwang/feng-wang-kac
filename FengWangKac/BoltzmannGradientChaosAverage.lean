import FengWangKac.BoltzmannGradientChaosDerivative

/-! # Translation-uniform control of the regularized gradient -/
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

/-- A translated bound can be applied before averaging in the center. -/
theorem averaging (hf : Density f) (hg : SobolevSlice f G₀)
    (ha : Measurable h) (hn : ∀ v, 0 ≤ h v)
    (hh : ∀ w, Expected volume (fun z => h z * modulus f G₀ (w-z)) B)
    (n : ℕ) (w : Velocity) :
    Expected volume (fun z => h z * Temporal.slope (approx n f) (w-z)) B := by
  let P := fun p : Pair => Sharp.Sobolev.kernel n p.1 * (h p.2 * modulus f G₀ (w-p.1-p.2))
  have hk := kernel_density n
  have hm : Measurable P := (hk.measurable.comp measurable_fst).mul
    ((ha.comp measurable_snd).mul ((modulus_meas hf hg).comp
      ((measurable_const.sub measurable_fst).sub measurable_snd)))
  have hp (p : Pair) : 0 ≤ P p :=
    mul_nonneg (hk.nonneg _) (mul_nonneg (hn _) (modulus_nn _ _ _))
  have hi : Expected volume (fun z => Sharp.Sobolev.kernel n z * B) B :=
    ⟨hk.integrable.mul_const _,by rw [integral_mul_const,hk.mass,one_mul]⟩
  have hu := Temporal.joint hm hp hi (ae_of_all _ fun z => (hh (w-z)).scale (hk.nonneg z))
  have hx : Expected volume (fun z => ∫ y, P (y,z)) B :=
    ⟨hu.integrable.integral_prod_right,(integral_prod_symm _ hu.integrable).symm.trans_le hu.le⟩
  refine hx.mono (ha.mul (((smooth hf.integrable n).continuous_fderiv le_rfl).norm.measurable.comp
    (measurable_const.sub measurable_id))) (fun z => mul_nonneg (hn _) (slope_nonneg _ _)) ?_
  intro z
  refine (mul_le_mul_of_nonneg_left (regularized hf hg n (w-z)) (hn z)).trans_eq ?_
  rw [change,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun y => by
    dsimp only [P]
    rw [sub_right_comm w z y, mul_left_comm])

def weight (γ ρ : ℝ) (z : Velocity) := rim ρ ‖z‖ (‖z‖^(γ+1))

def Cost (γ ρ : ℝ) (f : Velocity → ℝ) (B : ℝ) :=
  ∀ w, Expected volume (fun z => weight γ ρ z * modulus f (canonical f) (w-z)) B

theorem weight_meas (γ ρ : ℝ) : Measurable (weight γ ρ) :=
  rim_meas _ measurable_id.norm (measurable_id.norm.pow_const _)

theorem weight_nn (γ ρ : ℝ) (z : Velocity) : 0 ≤ weight γ ρ z :=
  rim_nn _ _ (Real.rpow_nonneg (norm_nonneg _) _)

theorem pre (hf : Density f) (hg : SobolevSlice f (canonical f))
    (hh : Cost γ ρ f B) (hρ : 0 < ρ) (n : ℕ) (w : Velocity) :
    Expected (spinLaw γ) (rimSlope ρ (approx n f) w) B := by
  let F := fun z : Velocity => rim ρ ‖z‖ (Temporal.slope (approx n f) (w-z) * ‖z‖)
  have hm : Measurable F := rim_meas _ measurable_id.norm
    ((((smooth hf.integrable n).continuous_fderiv le_rfl).norm.measurable.comp
      (measurable_const.sub measurable_id)).mul measurable_id.norm)
  have hi : Expected (powerLaw γ) F B := by
    rw [powerLaw_expected]
    have he : (fun z => ‖z‖ ^ γ * F z) =
        fun z => weight γ ρ z * Temporal.slope (approx n f) (w-z) := by
      funext z
      simp only [F,weight,rim]
      split
      · rename_i h
        rw [Real.rpow_add (hρ.trans_le h),Real.rpow_one]
        ring
      simp
    rw [he]
    exact averaging hf hg (weight_meas γ ρ) (weight_nn γ ρ) hh n w
  simpa only [F,rimSlope,spoke_norm,partner] using spinLaw_expected γ 0 hm hi

end GradientChaos
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
