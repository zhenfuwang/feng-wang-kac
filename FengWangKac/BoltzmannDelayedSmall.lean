import FengWangKac.BoltzmannDelayedPrice

/-! # The gradient integral vanishes on every fixed forward cone -/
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
namespace Delayed
variable {G₀ : Velocity → Velocity} {P₃ Q₃ Y₀ A₃ α₃ σ₀ : ℝ}
open Sharp.Sobolev
open TopologicalSpace

open Continuation.PairLimit Continuation.Partial
open Real
variable {J₂ A₂ H₂ C₀ L₂ G₂ δ₁ δ₂ : ℝ}
variable {Y₂ P₂ R₂ : ℕ → ℝ}

theorem small_action (hl : S.Limit φ u) (hs : 0 ≤ s) (ha : 0 < A) (he : γ+2 = -A)
    (hH : 0 < H) (hε : 0 < ε) :
    ∃ d > (0:ℝ), ∀ ρ ∈ Ioo (0:ℝ) d, ∀ a ≥ s, ∀ t ≥ a, t-s ≤ H*ρ^A →
      action b γ u a t ρ ≤ ε := by
  let F := GradientChaos.factor b
  have hF : 0 ≤ F := mul_nonneg (by norm_num) S.base.nonneg
  let x := ε / ((F+1)*H)
  have hx : 0 < x := by unfold x; positivity
  obtain ⟨d,hd,h⟩ := small_price hl hs ha he hH hx
  refine ⟨d,hd,fun ρ hr a h₁ t h₂ h₃ => ?_⟩
  have h₀ := hr.1
  have hi : (∫ r in Ioc a t, GradientChaos.price γ ρ (u r)) ≤
      ∫ _ : ℝ in Ioc a t, x * ρ^(-A) := by
    refine integral_mono_ae (GradientChaos.price_int hl (hs.trans h₁) h₀ _)
      (integrableOn_const measure_Ioc_lt_top.ne) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hy
    exact h ρ hr r (h₁.trans hy.1.le) ((sub_le_sub_right hy.2 _).trans h₃)
  rw [setIntegral_const,Real.volume_real_Ioc_of_le h₂,smul_eq_mul] at hi
  have hw : t-a ≤ H*ρ^A := (sub_le_sub_left h₁ t).trans h₃
  refine (mul_le_mul_of_nonneg_left (hi.trans (mul_le_mul_of_nonneg_right hw
    (by positivity))) hF).trans ?_
  rw [show F*(H*ρ^A*(x*ρ^(-A))) = F*H*x by
    rw [Real.rpow_neg h₀.le]
    have : 0 < ρ^A := by positivity
    field_simp]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) hH.le) hx.le).trans_eq
      (mul_div_cancel₀ _ (by positivity))

end Delayed
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
