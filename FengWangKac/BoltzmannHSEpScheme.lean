import FengWangKac.BoltzmannHSEpFloor

/-! # Uniform positivity on every finite approximation interval -/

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
open Viscosity

theorem scheme_floor (S : Scheme b γ f) {T : ℝ} (hT : 0 ≤ T) :
    ∃ c > (0:ℝ), ∃ A > (0:ℝ), ∀ n : ℕ, ∀ t ∈ Icc 0 T, ∀ v,
      bell c A v ≤ S.path n t v := by
  obtain ⟨c,C,a,A,L,hf⟩ := S.slice 0 (le_rfl : (0:ℝ) ≤ 0)
  rw [S.initial] at hf
  have hc := hf.bounds.lower_pos
  have ha := hf.bounds.exponent
  let Y := b.betaTwo + S.extra.betaTwo
  let B := Fisher.cubicCap f
  have hB : 0 ≤ B := by
    obtain ⟨_,_,_,_,hb,_⟩ := S.angular 0
    obtain ⟨_,_,_,_,_,hu⟩ := S.regular 0 T hT
    have hh := Fisher.regular_cubic hu hb (S.kinetic _) (S.gap _) (Scheme.square γ 0)
      (left_mem_Icc.mpr hT)
    rw [S.initial] at hh
    exact Spread.cubic_nonneg (Spread.background hf) hh
  have hy : 0 < Y := add_pos b.second_pos S.extra.second_pos
  have hm := Spread.moment_nonneg hB
  let d := 1 + 4*Spread.moment B*Y*(1+A)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨Decay.amplitude c d T,amplitude_pos hc d T,A,ha,fun n t ht v => ?_⟩
  obtain ⟨_,_,_,_,hb,_⟩ := S.angular n
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular n T hT
  have h₀ (s) (hs : s ∈ Icc (0:ℝ) T) :
      Expected volume (fun y => S.path n s y^3) B := by
    have h := Fisher.regular_cubic hu hb (S.kinetic n) (S.gap n) (Scheme.square γ n) hs
    rwa [S.initial] at h
  have hi : ∀ v, bell c A v ≤ S.path n 0 v := by rw [S.initial]; exact hf.bounds.lower
  have hp : Spread.basePrice (S.law n) B*(1+A) < d := by
    have h' : (S.law n).betaTwo ≤ Y := (Dominates.of_scheme S n).upper
    unfold d Spread.basePrice
    exact lt_of_le_of_lt (by gcongr) (lt_add_of_pos_left _ one_pos)
  exact (mul_le_mul_of_nonneg_right (amplitude_mono hc.le hd.le ht.2) (exp_pos _).le).trans
    (compare_floor hu hb (S.kinetic n) h₀ hc ha hi hp ht v)


end FengWangKac.Boltzmann.Continuation.Partial
