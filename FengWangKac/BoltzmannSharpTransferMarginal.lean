import FengWangKac.BoltzmannSharpTransferTime
import FengWangKac.BoltzmannHSUbcRigid

/-! # Variation of product laws and exchangeable mixtures -/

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
namespace SharpTransfer
variable {D₂ P₂ r₂' r₃' X₀ γ₀ α₀ A₂ Y₀ D₃ : ℝ}

theorem tensor_distance (hf : Density f) (hg : Density g) (k : ℕ) :
    (∫ V : Configuration k, |tensorDensity f V - tensorDensity g V|) ≤
      2*k*positiveMass f g := by
  let h := fun v => min (f v) (g v)
  have hp : ∀ v, 0 ≤ h v := fun v => le_min (hf.nonneg v) (hg.nonneg v)
  have eh : h = fun v => f v - max 0 (f v-g v) := by
    funext v
    simp only [h]
    rcases le_total (f v) (g v) with he|he
    · rw [min_eq_left he,max_eq_left (sub_nonpos.mpr he),sub_zero]
    rw [min_eq_right he,max_eq_right (sub_nonneg.mpr he)]
    ring
  have hi : Integrable h := by
    rw [eh]
    exact hf.integrable.sub (positiveMass_int hf hg)
  have hm : (∫ v, h v) = 1-positiveMass f g := by
    rw [eh,integral_sub hf.integrable (positiveMass_int hf hg),hf.mass,positiveMass]
  have i₁ := tensorDensity_integrable (N := k) hf.integrable
  have i₂ := tensorDensity_integrable (N := k) hg.integrable
  have i₃ := (tensorDensity_integrable (N := k) hi).const_mul (2:ℝ)
  calc
    _ ≤ ∫ V : Configuration k,
        tensorDensity f V + tensorDensity g V - 2 * tensorDensity h V := by
      refine integral_mono (i₁.sub i₂).abs ((i₁.add i₂).sub i₃) fun V => ?_
      have h₁ : tensorDensity h V ≤ tensorDensity f V :=
        Finset.prod_le_prod (fun i _ => hp _) fun i _ => min_le_left _ _
      have h₂ : tensorDensity h V ≤ tensorDensity g V :=
        Finset.prod_le_prod (fun i _ => hp _) fun i _ => min_le_right _ _
      change |tensorDensity f V - tensorDensity g V| ≤
        tensorDensity f V + tensorDensity g V - 2*tensorDensity h V
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    _ ≤ _ := by
      have hl := one_add_mul_le_pow (show -2 ≤ -positiveMass f g by
        linarith [(positiveMass_range hf hg).2]) k
      rw [integral_sub (f := fun V => tensorDensity f V + tensorDensity g V)
        (i₁.add i₂) i₃,integral_add i₁ i₂,integral_const_mul,
        tensorDensity_mass_one hf.mass,tensorDensity_mass_one hg.mass,integral_tensorDensity,hm]
      rw [sub_eq_add_neg (1:ℝ)]
      linarith

theorem mixture_distance (Λ₀ : DeFinetti Y I) (hf : Density f) (k : ℕ) :
    (∫ V : Configuration k, |tensorDensity f V - Y k V|) ≤ 2*k*total Λ₀ f := by
  have hi : Integrable (fun z : Sample × Configuration k => tensorDensity f z.2)
      (Λ₀.μ.prod volume) :=
    (tensorDensity_integrable hf.integrable).comp_snd Λ₀.μ
  have hj := tensor_joint_int Λ₀ k
  have hx := (hi.sub' hj).abs
  calc
    _ ≤ ∫ V : Configuration k,
        (∫ ξ, |tensorDensity f V - tensorDensity (Λ₀.f ξ) V| ∂Λ₀.μ) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
        hx.integral_prod_right ?_
      filter_upwards [Λ₀.tensor k,hj.prod_left_ae] with V hV hv
      rw [hV]
      have he := abs_integral_le_integral_abs (μ := Λ₀.μ) (f := fun ξ =>
        tensorDensity f V - tensorDensity (Λ₀.f ξ) V)
      rw [integral_sub (integrable_const _) hv] at he
      simpa using he
    _ ≤ _ := by
      rw [← integral_prod_symm _ hx,integral_prod _ hx,total,← integral_const_mul]
      exact integral_mono hx.integral_prod_left ((total_int Λ₀ hf).const_mul _) fun ξ =>
        tensor_distance hf (Λ₀.density ξ) k

end SharpTransfer
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
