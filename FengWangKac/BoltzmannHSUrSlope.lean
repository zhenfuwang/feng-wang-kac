import FengWangKac.BoltzmannHSUqStability
import FengWangKac.BoltzmannHSLpPersistence

/-! # Uniform growth estimates at peaks for varying collision laws -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Partial.Smoothing
open Appendix Appendix.ClassicalUpgrade.HigherOrder
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
open Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

variable {u' w₁ w₂ : ℝ → Velocity → ℝ} {f₁ f₂ g₁ g₂ : Velocity → ℝ}
variable {L₁ L₂ M₁ M₂ : ℝ} {I : Set ℝ}
variable {φ : ℕ → ℕ} {S : Viscosity.Scheme b γ f}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {κ Λ : ℝ} {E J₀ : Set ℝ}
variable {γ' : ℝ}
theorem loss_order (hγ : VerySoft γ) (hγ' : VerySoft γ') (he : γ ≤ γ')
    (hf : PositiveDensity f) (hc : Continuous f) (hm : ∀ w, f w ≤ M) (v : Velocity) :
    loss γ' f v ≤ 1 + loss γ f v := by
  have hs : Measurable (fun z => f (v-z)) := by fun_prop
  have ht : Expected volume (fun z => f (v-z)) 1 :=
    ⟨(integrable_comp_sub_left _ v).mpr hf.integrable,by rw [integral_sub_left_eq_self,hf.mass]⟩
  have hi : Expected (powerLaw γ) (fun z => f (v-z)) (momentCost γ M 1) :=
    (hγ.translated v hc.measurable (fun _ => (hf.pos _).le) hm
      ⟨hf.integrable,hf.mass.le⟩).mono hs (fun _ => (hf.pos _).le)
      (fun z => le_mul_of_one_le_left (hf.pos _).le (le_add_of_nonneg_right (sq_nonneg _)))
  have hl : Expected (powerLaw γ) (fun z => f (v-z)) (loss γ f v) :=
    ⟨hi.integrable,(integral_preserving (spinLaw_preserving γ 0) hs.aestronglyMeasurable).symm.le⟩
  refine (spinLaw_expected γ' 0 hs (powerLaw_expected.mpr
    ((ht.add (powerLaw_expected.mp hl)).mono (by fun_prop)
      (fun z => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hf.pos _).le) ?_))).le
  intro z
  have hh := mul_le_mul_of_nonneg_right (power_order hγ' hγ he z) (hf.pos (v-z)).le
  rwa [add_mul,one_mul] at hh

theorem scheme_slope (S : Scheme b γ f) (hT : 0 ≤ T) (hα : 0 < α) (he : γ+α = -2) :
    ∃ P > (0:ℝ), ∀ n, ∀ t ∈ Icc 0 T, ∀ v, (∀ w, S.path n t w ≤ S.path n t v) →
      softQ (S.law n) (exponent γ n) (S.path n t) v ≤ P * S.path n t v^(1+α) := by
  obtain ⟨c,hc,A,_,hf⟩ := scheme_floor S hT
  let Y := b.betaTwo + S.extra.betaTwo
  let B := Fisher.cubicCap f
  let K := 2*((∫ z, Critical.kernel γ 3 z)+B)
  let R := 1 + |K| + 1/c^α
  have hY : 0 < Y := add_pos b.second_pos S.extra.second_pos
  have hR : 0 < R := by unfold R; positivity
  refine ⟨2*Y*R,by positivity,fun n t ht v hm => ?_⟩
  obtain ⟨_,_,_,_,hb,_⟩ := S.angular n
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular n T hT
  have hs := hu.slice _ ht
  have hv := hs.density.pos v
  have hB := Fisher.regular_cubic hu hb (S.kinetic n) (S.gap n) (Scheme.square γ n) ht
  rw [S.initial] at hB
  have hl : loss γ (S.path n t) v ≤ S.path n t v^α * K :=
    Critical.cubic_loss S.soft hα he hs.density hs.continuous hm hB v
  have ho := loss_order S.soft (S.kinetic n) (exponent_range S.below n).1.le
    hs.density hs.continuous hm v
  have hc' : c ≤ S.path n t v := by simpa [bell] using (hf n t ht 0).trans (hm 0)
  have h₀ : 1 ≤ S.path n t v^α * (1/c^α) := by
    rw [mul_one_div,le_div_iff₀ (by positivity),one_mul]
    exact Real.rpow_le_rpow hc.le hc' hα.le
  have hh : loss (exponent γ n) (S.path n t) v ≤ S.path n t v^α * R := by
    unfold R
    linarith only [ho,hl,h₀,mul_le_mul_of_nonneg_left (le_abs_self K)
      (by positivity : 0 ≤ S.path n t v^α),Real.rpow_pos_of_pos hv α]
  refine (Critical.peak_drift (S.kinetic n) hb hs hm).trans ?_
  have hp := (S.law n).second_pos
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*(S.law n).betaTwo*S.path n t v)).trans ?_
  rw [Real.rpow_add hv,Real.rpow_one]
  calc
    _ ≤ 2*Y*S.path n t v*(S.path n t v^α*R) := by
      have hi : (S.law n).betaTwo ≤ Y := (Dominates.of_scheme S n).upper
      gcongr
    _ = _ := by ring

end Continuation.Partial.Smoothing
end FengWangKac.Boltzmann
