import FengWangKac.BoltzmannGradientChaosBudget
import FengWangKac.BoltzmannSharpTransferGlobal

/-! # Mixture comparison on the interval scale fixed by the physical gradient -/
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
open Renewal.Sampling

def departure (γ ν₀ : ℝ) (u : ℝ → Velocity → ℝ) (s t : ℝ) :=
  (t-s) * amount ν₀ u s t ^ ((γ+4)/(-2-γ-ν₀))

theorem nonneg (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) (hs : 0 ≤ s) (ht : s ≤ t) :
    0 ≤ departure γ ν₀ u s t := by
  have h := sub_nonneg.mpr ht
  have he := h.trans (value hl hb hu hs ht).2
  unfold departure
  positivity

theorem stability (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hn : factor b ≤ (n:ℝ)/2)
    (B : Mixture b γ f I U₀) (hs : 0 ≤ s) (ht : s < t) :
    mixtureGap B u t ≤ 2^n * (mixtureGap B u s +
      (SharpTransfer.error b f * 2^(γ+4)) * departure γ ν₀ u s t * (1+I^2)) := by
  let σ₀ := -2-γ-ν₀
  have hσ : 0 < σ₀ := by unfold σ₀; linarith
  have hν : ν₀ < 1 := by linarith [S.soft.1]
  let d := amount ν₀ u s t
  let r := d^σ₀⁻¹
  have hd : 0 < d := (sub_pos.mpr ht).trans_le (value hl hb hν hs ht.le).2
  have hr : 0 < r := by unfold r; positivity
  have he := price_integral hl hb hν hs ht.le hr hσ.le (by unfold σ₀; ring)
  have h₁ : r^(-σ₀)*d = 1 := by
    unfold r
    rw [← Real.rpow_mul hd.le,mul_neg,inv_mul_cancel₀ hσ.ne',Real.rpow_neg_one,inv_mul_cancel₀ hd.ne']
  have h₂ : (2*r)^(γ+4) = 2^(γ+4)*d^((γ+4)/σ₀) := by
    rw [Real.mul_rpow zero_le_two hr.le]
    unfold r
    rw [← Real.rpow_mul hd.le,div_eq_inv_mul]
  have ha := control hl hs (show 0 < 2*r by positivity) (price_int hl hs hr t) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    rw [mul_div_cancel_left₀ r (by norm_num : (2:ℝ) ≠ 0)]
    exact ⟨price_nn hl (hs.trans ha.1.le) hr,cost hl (hs.trans ha.1.le) hr⟩)
  have hi : (∫ a in Ioc s t, factor b * price γ r (u a)) ≤ (n:ℝ)/2 := by
    rw [integral_const_mul]
    have hh : 0 ≤ factor b := mul_nonneg (by norm_num) S.base.nonneg
    exact (mul_le_of_le_one_right hh (he.trans_eq h₁)).trans hn
  refine (B.stability hl hs ht.le ha n hi).trans_eq ?_
  rw [setIntegral_const,Real.volume_real_Ioc_of_le ht.le,smul_eq_mul,h₂]
  change _ = _ * (_ + _ * ((t-s)*d^((γ+4)/σ₀)) * _)
  ring

end GradientChaos
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
