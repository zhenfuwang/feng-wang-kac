import FengWangKac.BoltzmannHSEvPeak

/-! # Interior smoothing by the time-weighted maximum principle -/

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
variable {I : Set ℝ} {t t₀ : ℝ} {u' : ℝ → Velocity → ℝ}
def Dissipates (I : Set ℝ) (u u' : ℝ → Velocity → ℝ) (n : ℕ) (d U : ℝ) :=
  ∀ ⦃t⦄, t ∈ I → ∀ ⦃xs⦄, Fits xs 1 → xs.length = n →
    ∀ ⦃Z⦄, 1 ≤ Z → U ≤ Z^d → Highest n d Z (u t) →
      ∀ ⦃h ξ v⦄, Peak d Z h ξ v (directions xs (u t)) →
        inc ξ (directions xs (u' t)) v ≤ -(Z^d)*height d Z h

theorem interior_stage (n : ℕ) (hd : Margin d) (ha : a < τ) (hT : τ ≤ T) (U : ℝ) :
    ∃ Z ≥ (1:ℝ), ∀ u u', Stable (Icc a T) u → Stable (Icc a T) u' →
      Evolves (Icc a T) u u' → Dissipates (Icc a T) u u' n d U →
        ∀ t ∈ Icc τ T, Highest n d Z (u t) := by
  obtain ⟨B,hB,hb⟩ := threshold_exists hd (ha.trans_le hT) U
  let Z := max 1 (B / clock a τ d)
  refine ⟨Z,le_max_left _ _,fun u u' hu hu' he hh => ?_⟩
  have hi : Upper u n a T d B := by
    by_contra hm
    obtain ⟨xs,t,v,h,ξ,hl,hval,hmax⟩ := winner hu hd hB hm
    obtain ⟨ht,M,hM,hs,htop,hpeak⟩ := extract hd hl (hB.trans hval) hmax
    obtain ⟨hm',hr,hp⟩ := hb t ht M hM (hval.trans_eq hs)
    obtain ⟨hw,hn,ht',hh',hx⟩ := hl
    have h₁ := hh ht' hw hn hm' hr htop hpeak
    have h₂ := weighted_max hu hu' he ht hw hh'.1
      (ξ := ξ) (v := v) (fun r hy => hmax xs r v h ξ ⟨hw,hn,hy,hh',hx⟩)
    rw [hpeak.attained] at h₂
    have h₃ := mul_lt_mul_of_pos_right hp (height_pos hM hh'.1 d)
    linarith only [h₂,h₃,mul_le_mul_of_nonneg_left h₁ (sub_pos.mpr ht.1).le]
  intro t ht
  have hp := clock_pos hd ha
  have hq := (div_le_iff₀ hp).mp (show B / clock a τ d ≤ Z from le_max_right _ _)
  have hz : 0 ≤ Z := zero_le_one.trans (le_max_left _ _)
  refine hi.at_time hd ⟨ha.trans_le ht.1,ht.2⟩ ?_
  rw [mul_comm]
  exact hq.trans (mul_le_mul_of_nonneg_left (clock_mono hd ha.le ht.1) hz)


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
