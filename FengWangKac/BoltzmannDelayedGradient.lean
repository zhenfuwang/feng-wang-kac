import FengWangKac.BoltzmannDelayedGrowth

/-! # Stability on a later interval with the exact exponential coefficient -/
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

def action (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (s t ρ : ℝ) :=
  GradientChaos.factor b * (∫ r in Ioc s t, GradientChaos.price γ ρ (u r))

def error (b : Angular) (f : Velocity → ℝ) (γ I : ℝ) :=
  SharpTransfer.error b f * (2:ℝ)^(γ+4) * (1+I^2)

theorem error_nn (hl : S.Limit φ u) (I : ℝ) : 0 ≤ error b f γ I := by
  have h := (SharpTransfer.costs hl).2
  unfold error
  positivity

theorem action_mono (hl : S.Limit φ u) (hs : 0 ≤ s) (ht : a ≤ t) (hr : 0 < ρ) :
    action b γ u s a ρ ≤ action b γ u s t ρ := by
  have h₀ : 0 ≤ GradientChaos.factor b := mul_nonneg (by norm_num) S.base.nonneg
  refine mul_le_mul_of_nonneg_left (segment_mono (GradientChaos.price_int hl hs hr t)
    ?_ (Ioc_subset_Ioc_right ht)) h₀
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r h
  exact GradientChaos.price_nn hl (hs.trans h.1.le) hr

theorem stability (hl : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ t) (hr : 0 < ρ)
    (B : Mixture b γ f I U₀) :
    mixtureGap B u t ≤ exp (action b γ u s t ρ) *
      (mixtureGap B u s + (t-s)*error b f γ I * ρ^(γ+4)) := by
  have hc := GradientChaos.control hl hs (show 0 < 2*ρ by positivity)
    (GradientChaos.price_int hl hs hr t) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
      have ha' := hs.trans ha.1.le
      rw [mul_div_cancel_left₀ ρ (by norm_num : (2:ℝ) ≠ 0)]
      exact ⟨GradientChaos.price_nn hl ha' hr,GradientChaos.cost hl ha' hr⟩)
  refine (gronwall (B.subsolution hl hs hc) ht).trans_eq ?_
  rw [integral_const_mul,setIntegral_const,Real.volume_real_Ioc_of_le ht,smul_eq_mul,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le,action,error]
  ring

theorem later (hl : S.Limit φ u) (hs : 0 ≤ s) (hτ : 0 < τ) (hT : s+τ ≤ T)
    (ht : T ≤ t) (hr : 0 < ρ) (B : Mixture b γ f I U₀) :
    mixtureGap B u T ≤ exp (action b γ u (s+τ) t ρ) *
      (mixtureGap B u (s+τ) + (t-s)*error b f γ I * ρ^(γ+4)) := by
  have h₁ := add_nonneg hs hτ.le
  have h₂ := error_nn hl I
  have h₃ := (B.gap_range hl h₁).1
  have h₄ := sub_nonneg.mpr hT
  refine (stability hl h₁ hT hr B).trans
    (mul_le_mul (Real.exp_le_exp.mpr (action_mono hl h₁ ht hr)) ?_ (by positivity)
      (Real.exp_pos _).le)
  gcongr
  linarith

end Delayed
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
