import FengWangKac.BoltzmannHSEuPartner

/-! # Hölder control of the full differentiated collision -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

open Appendix.Regularized Decay
variable {c₀ A₀ Λ : ℝ}
open Viscosity Appendix.ClassicalUpgrade
open Appendix.ClassicalUpgrade.HigherOrder
namespace Smoothing

variable {ν₁ μ α₀ Λ₀ W H : ℝ} {β₁ : ℝ → ℝ}
variable {ξ ξ' y₀ y₁ y₂ : Velocity} {J : Spin}
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
variable {xs ys zs : List Velocity} {i j' n' : ℕ}
variable {g₁ g₂ : Velocity → ℝ} {i' k₀ k₁ n₀ n₁ : ℕ}
variable {k₂ k₃ : ℕ}
structure Peak (d Z h : ℝ) (ξ v : Velocity) (g : Velocity → ℝ) : Prop where
  range : h ∈ Ioc (0:ℝ) 1
  displacement : ‖ξ‖ ≤ h
  attained : inc ξ g v = height d Z h
  maximal : ∀ w, inc ξ g w ≤ inc ξ g v

theorem peak (hg : Increments d Z g)
    (hh : h ∈ Ioc (0:ℝ) 1) (hx : ‖ξ‖ ≤ h)
    (he : inc ξ g v = height d Z h) : Peak d Z h ξ v g :=
  ⟨hh,hx,he,fun w => ((le_abs_self _).trans (hg hh hx w)).trans_eq he.symm⟩

def fullCost (n k : ℕ) (R W B K γ₀ : ℝ) :=
  4 * spinBudget γ₀ B 1 * W^2 + partnerBudget k R W γ₀ K +
    2^n * (mixedCost k R W γ₀ * W)

theorem Family.collision (H : Family n k₀ d R Z f) (hf : Fast f)
    (hγ : VerySoft γ) (hγ₀ : VerySoft γ₀) (he : γ₀ ≤ γ) (hb : b.Folded)
    (hd : Margin d) (hg : 18*d ≤ 3+γ₀) (hk : Deep d k₀) (hw : Window b d W)
    (hz : 1 ≤ Z) (hr : startCost R ≤ Z^d)
    (hxs : Fits xs 1) (hL : xs.length = n)
    (hp : PositiveDensity f) (ht : TranslationBound f K) (hK : 0 ≤ K)
    (hu : ∀ w, |f w| ≤ R) (ha : TwoGaussians f c C a A) (hB : Background f B)
    (hm : Peak d Z h ξ v (directions xs f)) :
    2*inc ξ (directions xs (Decay.collision (full b γ) f f)) v +
      credit b c A d Z h v ≤ fullCost n k₀ R W B K γ₀ * levy b d Z h := by
  obtain ⟨hh,hx,ht',hv⟩ := hm
  have h₀ := hx.trans hh.2
  have h₁ := hf.dirs hxs
  obtain ⟨_,hf'⟩ := hf.second
  obtain ⟨_,hg'⟩ := (h₁.increment h₀).second
  have h₂ := (H.top xs hxs hL).1
  have hi := (comparison_width hd hh hz hr h₂ ht').1
  have h₃ := lead hB ha hf' hg' h₁.cont h₂ hv ht' hx hd hh hz hr hγ hγ₀ he hb hw
  have h₄ := H.partner hf hγ hγ₀ he hb hd hg hk hw hz hh hx hi v hxs hL hp ht hK hu
  have h₅ := H.remainder hf hγ hγ₀ he hb hd hk hw hz hh hx v hxs hL
  rw [h₁.step hf hγ hb h₀,Pi.add_apply] at h₅
  have h₆ := mul_le_mul_of_nonneg_left (hw.demand hz hh hi)
    (mul_nonneg (show 0 ≤ (2:ℝ)^n by positivity) (mixed_nonneg k₀ R hw.positive.le γ₀))
  unfold fullCost
  linarith only [h₃,h₄,h₅,h₆]


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
