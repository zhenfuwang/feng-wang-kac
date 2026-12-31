import FengWangKac.BoltzmannHSEuAbsorb

/-! # Static smoothing at every large Hölder maximum -/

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
def threshold (n k : ℕ) (R W B K γ₀ c A d : ℝ) :=
  max (startCost R)
    (|fullCost n k R W B K γ₀ + 2*W| * sweep*spaceCost k R d / floorCost c A)

theorem drift (hs : Supply n k₀ d M f) (hf : Fast f)
    (hγ : VerySoft γ) (hγ₀ : VerySoft γ₀) (he : γ₀ ≤ γ) (hb : b.Folded)
    (hd : Margin d) (hg : 18*d ≤ 3+γ₀) (hk : Deep d k₀) (hw : Window b d W)
    (hz : 1 ≤ Z)
    (hr : threshold n k₀ (bundle k₀ M) W B K γ₀ c A d ≤ Z^d)
    (hxs : Fits xs 1) (hL : xs.length = n)
    (hp : PositiveDensity f) (ht : TranslationBound f K) (hK : 0 ≤ K)
    (ha : TwoGaussians f c C a A) (hB : Background f B)
    (htop : Highest n d Z f) (hm : Peak d Z h ξ v (directions xs f)) :
    inc ξ (directions xs (Decay.collision (full b γ) f f)) v ≤
      -(Z^d)*height d Z h := by
  rw [threshold,max_le_iff] at hr
  have H := hs.family hf hp htop hd hz
  have hm' : M ≤ bundle k₀ M :=
    (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
  have h₁ := H.collision hf hγ hγ₀ he hb hd hg hk hw hz hr.1 hxs hL hp ht hK
    (fun w => (hs.bound w).trans hm') ha hB hm
  obtain ⟨hu,hi,_⟩ := H.top xs hxs hL
  have h₂ := collect hm hd hk hz H.positive hi ha.lower_pos A b hr.2
  have h₃ := (comparison_width hd hm.range hz hr.1 hu hm.attained).1
  have h₄ := (demand_growth hd hz hm.range).trans (hw.demand hz hm.range h₃)
  linarith only [h₁,h₂,h₄]


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
