import FengWangKac.BoltzmannPeakAbsoluteLow

/-! # Total change of the part below the reciprocal cutoff -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace SharpPeak.Physical.Variation
open Fisher.LocalCap Nested.Endpoint.Polynomial
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
open Peaks Smoothing
open Appendix.Regularized hiding height
variable {F B₀ : ℝ → ℝ}
open Appendix.ClassicalUpgrade Appendix.ClassicalUpgrade.HigherOrder
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
variable {Z₀ Z₁ : ℝ → ℝ} {E₀ : Set ℝ} {a₀ a₁ a₂ d₁ V₀ A₀ : ℝ}
variable {ξ : Velocity} {m₁ : ℕ}
variable {E₁ : Set ℝ} {E₂ : ℕ → Set ℝ}
open scoped Interval NNReal
variable {I₀ : ℕ → ℝ × ℝ} {J₀ : Finset ℕ} {F₀ : ℝ → ℝ}
variable {X₀ : Set (ℝ × ℝ)} {x₀ y₀ : ℝ}

theorem residual (hc : ContinuousOn F (Ioi 0)) (hs : 0 < s) (hst : s ≤ t)
    (hg : 0 < G) (hb : ∀ r, 0 ≤ B₀ r) (hi : IntegrableOn B₀ (Ioc s t))
    (h : ∀ a b, s ≤ a → a ≤ b → b ≤ t → F a ≤ F b + G*(∫ r in a..b, B₀ r))
    (hδ : 0 < δ) (hn : 0 ≤ F s)
    (hu : ∀ i ∈ J₀, (I₀ i).1 ∈ Icc s t ∧ (I₀ i).2 ∈ Icc s t)
    (hd : Set.PairwiseDisjoint (↑J₀) (fun i => uIoc (I₀ i).1 (I₀ i).2)) :
    ∑ i ∈ J₀, dist (min (F (I₀ i).1) δ) (min (F (I₀ i).2) δ) ≤
      δ + 2*G*(∫ r in s..t, low F B₀ δ r) := by
  let Z := low F B₀ δ
  let V := fun x => G*(∫ r in s..x, Z r)
  have hv (x) (hx : x ∈ Icc s t) (y) (hy : y ∈ Icc s t) (hxy : x ≤ y) :
      V y = V x+G*(∫ r in x..y, Z r) := by
    unfold V
    rw [← mul_add]
    have hk : IntegrableOn Z (Ioc s t) := low_int hc hi δ
    rw [intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).mpr
        (hk.mono_set (Ioc_subset_Ioc le_rfl hx.2)))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr
        (hk.mono_set (Ioc_subset_Ioc hx.1 hy.2)))]
  have hm : MonotoneOn V (Icc s t) := by
    intro x hx y hy hxy
    rw [hv x hx y hy hxy]
    exact le_add_of_nonneg_right (mul_nonneg hg.le (intervalIntegral.integral_nonneg hxy
      (fun _ _ => low_nn hb F δ _)))
  have hl : MonotoneOn ((fun r => min (F r) δ) + V) (Icc s t) := by
    intro x hx y hy hxy
    have hh := low_drop hc (hs.trans_le hx.1) hxy hg hb (hi.mono_set (Ioc_subset_Ioc hx.1 hy.2))
      (fun a b ha hab hb => h a b (hx.1.trans ha) hab (hb.trans hy.2)) hδ
    simp only [Pi.add_apply,hv _ hx _ hy hxy]
    unfold Z
    linarith only [hh]
  refine (sum_diff hl hm hst hu hd).trans ?_
  unfold V Z
  rw [intervalIntegral.integral_same]
  linarith only [min_le_right (F t) δ,le_min hn hδ.le]

end SharpPeak.Physical.Variation
end FengWangKac.Boltzmann.Continuation.Partial
