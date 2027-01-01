import FengWangKac.BoltzmannSharpTransferTime
import FengWangKac.BoltzmannHSLqCanonical

/-! # Mollifying a Sobolev density without increasing the translated gradient bound -/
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

def approx (n : ℕ) (f : Velocity → ℝ) := convolve (Sharp.Sobolev.kernel n) f

theorem smooth (hf : Integrable f) (n : ℕ) : ContDiff ℝ 1 (approx n f) := by
  rw [approx, convolve_eq]
  exact (Sharp.Sobolev.compact n).contDiff_convolution_right _ hf.locallyIntegrable
    ((Sharp.Sobolev.regular n).of_le (by simp))

theorem kernel_density (n : ℕ) : Density (Sharp.Sobolev.kernel n) :=
  ⟨(Sharp.Sobolev.regular n).continuous.measurable,Sharp.Sobolev.nonneg _,
    (Sharp.Sobolev.regular n).continuous.integrable_of_hasCompactSupport (Sharp.Sobolev.compact n),
    (Sharp.Sobolev.bump n).integral_normed⟩

theorem change (f : Velocity → ℝ) (n : ℕ) (v : Velocity) :
    approx n f v = ∫ z, Sharp.Sobolev.kernel n z * f (v-z) := by
  rw [approx,convolve,← integral_sub_left_eq_self
    (fun y => Sharp.Sobolev.kernel n (v-y) * f y) volume v]
  simp only [sub_sub_cancel]

theorem density (hf : Density f) (n : ℕ) : Density (approx n f) := by
  have hk := kernel_density n
  let P := fun z : Pair => Sharp.Sobolev.kernel n z.1 * f (z.2-z.1)
  have hm : Measurable P := (hk.measurable.comp measurable_fst).mul
    (hf.measurable.comp (measurable_snd.sub measurable_fst))
  have hn (p : Pair) : 0 ≤ P p := mul_nonneg (hk.nonneg _) (hf.nonneg _)
  have he (z : Velocity) : (∫ v, P (z,v)) = Sharp.Sobolev.kernel n z := by
    dsimp only [P]
    rw [integral_const_mul,integral_sub_right_eq_self,hf.mass,mul_one]
  have hi := Temporal.joint hm hn (show Expected volume _ 1 from ⟨hk.integrable,hk.mass.le⟩)
    (ae_of_all _ fun z => ⟨(hf.integrable.comp_sub_right z).const_mul (Sharp.Sobolev.kernel n z),(he z).le⟩)
  refine ⟨(smooth hf.integrable _).continuous.measurable,fun v => ?_,?_,?_⟩
  · rw [change]
    exact integral_nonneg fun z => hn (z,v)
  · rw [show approx n f = fun v => ∫ z, P (z,v) from funext (change f n)]
    exact hi.integrable.integral_prod_right
  · simp_rw [fun v => change f n v]
    change (∫ v, ∫ z, P (z,v)) = 1
    rw [← integral_prod_symm _ hi.integrable,integral_prod _ hi.integrable]
    simp_rw [he]
    exact hk.mass

theorem strong (hf : Density f) :
    Tendsto (fun n => velocityL1 (approx n f) f) atTop (𝓝 0) := by
  exact scheffe (seq := fun n => approx n f) hf (fun n => (density hf n).integrable)
    (fun n => (density hf n).nonneg) (convolve_ae hf.integrable.locallyIntegrable)
    tendsto_const_nhds (fun n => (density hf n).mass.le)

end GradientChaos
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
