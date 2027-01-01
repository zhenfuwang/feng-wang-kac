import FengWangKac.BoltzmannGradientChaosTransfer
import FengWangKac.BoltzmannUniformScoreEndpoint

/-! # Measurable gradient potentials centered at all velocities -/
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

def regularWeight (γ ρ : ℝ) (z : Velocity) := (max ρ ‖z‖)^(γ+1)

def charge (γ ρ : ℝ) (f : Velocity → ℝ) (w v : Velocity) :=
  regularWeight γ ρ (w-v) * modulus f (canonical f) v

def price (γ ρ : ℝ) (f : Velocity → ℝ) :=
  ⨆ n : ℕ, ∫ v, charge γ ρ f (denseSeq Velocity n) v

theorem continuous_weight (γ : ℝ) (hρ : 0 < ρ) :
    Continuous (regularWeight γ ρ) :=
  (continuous_const.max continuous_norm).rpow_const
    fun _ => Or.inl (hρ.trans_le (le_max_left _ _)).ne'

theorem measurable (hl : S.Limit φ u) (hρ : 0 < ρ) :
    Measurable (fun t => price γ ρ (u t)) := by
  apply Measurable.iSup
  intro n
  suffices hm : Measurable (fun p : ℝ × Velocity => charge γ ρ (u p.1) (denseSeq Velocity n) p.2) from
    (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  exact ((continuous_weight γ hρ).measurable.comp (measurable_const.sub measurable_snd)).mul
    (hl.joint.sqrt.mul (canonical_meas hl.joint).norm)

theorem nn (γ ρ : ℝ) (f : Velocity → ℝ) (w v : Velocity) :
    0 ≤ charge γ ρ f w v := mul_nonneg
  (Real.rpow_nonneg ((norm_nonneg _).trans (le_max_right _ _)) _) (modulus_nn _ _ _)

theorem majorize (hγ : VerySoft γ) (hρ : 0 < ρ) (f : Velocity → ℝ) (w v : Velocity) :
    ‖charge γ ρ f w v‖ ≤ ρ^(γ+1) * modulus f (canonical f) v := by
  rw [Real.norm_of_nonneg (nn _ _ _ _ _)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos hρ (le_max_left _ _) (by linarith [hγ.2])) (modulus_nn _ _ _)

theorem continuous_charge (hρ : 0 < ρ) (hl : S.Limit φ u) (ht : 0 ≤ t) :
    Continuous (fun w => ∫ v, charge γ ρ (u t) w v) := by
  have hf := hl.density _ ht
  have hg := hl.canonical_slice ht
  apply continuous_of_dominated (bound := fun v => ρ^(γ+1) * modulus (u t) (canonical (u t)) v)
  · intro w
    exact (((continuous_weight γ hρ).measurable.comp (measurable_const.sub measurable_id)).mul
      (modulus_meas hf hg)).aestronglyMeasurable
  · exact fun w => ae_of_all _ (majorize S.soft hρ _ w)
  · exact (modulus_int hf hg).const_mul _
  exact ae_of_all _ fun v =>
    ((continuous_weight γ hρ).comp (continuous_id.sub continuous_const)).mul continuous_const

theorem mass (hl : S.Limit φ u) (ht : 0 ≤ t) :
    Expected volume (modulus (u t) (canonical (u t))) (1 + Fisher.information f) := by
  have hf := hl.density _ ht
  have hg := hl.canonical_slice ht
  have hm : Expected volume (u t) 1 := ⟨hf.integrable,hf.mass.le⟩
  have hi : Expected volume (fun v => ‖canonical (u t) v‖ ^ 2) (Fisher.information f) :=
    ⟨(memLp_two_iff_integrable_sq_norm hg.mem.aestronglyMeasurable).mp hg.mem,hl.fisher_solution.information ht⟩
  refine (hm.add hi).mono (modulus_meas hf hg) (modulus_nn _ _) (fun v => ?_)
  unfold modulus
  nlinarith only [sq_nonneg (√(u t v) - ‖canonical (u t) v‖),
    Real.sq_sqrt (hf.nonneg v),hf.nonneg v,sq_nonneg ‖canonical (u t) v‖]

end GradientChaos
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
