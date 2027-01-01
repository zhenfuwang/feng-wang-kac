import FengWangKac.BoltzmannGradientChaosPrice
import FengWangKac.BoltzmannRenewalAgreement

/-! # A logarithmic integral test for the physical gradient at a possible branching time -/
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

open Continuation.PairLimit

def test (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (s t : ℝ) : Prop :=
  ∃ᶠ n : ℕ in atTop,
    factor b * (∫ r in Ioc s t, price γ ((1/4:ℝ)^n) (u r)) ≤ (n:ℝ)/2

theorem remainder (hγ : VerySoft γ) (n : ℕ) :
    (2 * (1/4:ℝ)^n)^(γ+4) ≤ 2^(γ+4) * (1/4:ℝ)^n := by
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_self_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
      (by linarith [hγ.1])) (by positivity)

theorem short (hl : S.Limit φ u) (hs : 0 ≤ s) (hh : test b γ u s t) :
    ShortControl b γ u s t := by
  let C := volume.real (Ioc s t) * SharpTransfer.error b f * (2:ℝ)^(γ+4)
  refine ⟨fun n => (1/4:ℝ)^n * C,?_,?_⟩
  · have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1:ℝ)/2)
      (by norm_num)).mul_const C
    rw [zero_mul] at h
    refine h.congr (fun n => ?_)
    rw [← mul_assoc (2^n),← mul_pow]
    norm_num
  apply Frequently.mono hh
  intro n hn
  let r := (1/4:ℝ)^n
  have hr : 0 < r := by unfold r; positivity
  have hc := control hl hs (show 0 < 2*r by positivity) (price_int hl hs hr t) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    have ha' := hs.trans ha.1.le
    rw [mul_div_cancel_left₀ r (by norm_num : (2:ℝ) ≠ 0)]
    exact ⟨price_nn hl ha' hr,cost hl ha' hr⟩)
  refine ⟨_,_,hc,?_,?_⟩
  · rw [integral_const_mul]
    exact hn
  rw [setIntegral_const,smul_eq_mul,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (remainder S.soft n)
    (mul_nonneg measureReal_nonneg (SharpTransfer.costs hl).2)).trans_eq ?_
  unfold C
  ring

end GradientChaos
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
