import FengWangKac.BoltzmannAngularYoung

/-! # Merge grazing and non-grazing bounds in the regularized angular integral -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R D m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

open Sums
variable {F G H : ℝ → ℝ} {δ k : ℝ}

def farCost (θ : ℝ) := 3 / sin θ ^ 2

theorem farCost_nonneg (θ : ℝ) : 0 ≤ farCost θ := by unfold farCost; positivity

theorem angular_join (ht : FoldAngle θ) (hs : FoldAngle s)
    (hM : 0 ≤ M) (h₁ : s ∈ Ioc 0 θ → |H s| ≤ 2*M*sin s^2 + k * arcIntegral F s)
    (h₂ : |H s| ≤ 3*M) :
    |H s| ≤ (2+farCost θ)*M*sin s^2 + k * (Ioc 0 θ).indicator (arcIntegral F) s := by
  by_cases h : s ∈ Ioc 0 θ
  · rw [indicator_of_mem h]
    refine (h₁ h).trans (add_le_add ?_ le_rfl)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (farCost_nonneg θ)) hM) (sq_nonneg _)
  rw [indicator_of_notMem h,mul_zero,add_zero]
  have he : θ ≤ s := le_of_not_ge fun e => h ⟨hs.1,e⟩
  have hp := ht.sin_pos
  have hl := pow_le_pow_left₀ hp.le (ht.sin_le hs he) 2
  have hu : 3 ≤ farCost θ*sin s^2 := by
    unfold farCost
    exact le_trans (le_of_eq (div_mul_cancel₀ 3 (pow_pos hp 2).ne').symm)
      (mul_le_mul_of_nonneg_left hl (by positivity))
  refine h₂.trans ?_
  linarith only [mul_le_mul_of_nonneg_right hu hM,mul_nonneg hM (sq_nonneg (sin s))]

theorem PowerAngles.absorb (h : PowerAngles b β ν θ c C) (hε : ε ∈ Ioc (0:ℝ) 1)
    (hδ : 0 < δ) (hk : 0 ≤ k) (hM : 0 ≤ M)
    (hF : IntegrableOn F (Ioc 0 θ)) (hp : ∀ s ∈ Ioc 0 θ, 0 ≤ F s)
    (hG : Integrable G (regularAngles b ν θ ε)) (hg : ∀ s, 0 ≤ G s)
    (hb : ∀ s ∈ Ioc 0 θ, F s ^ 2 ≤ G s) (hH : Measurable H)
    (h₁ : ∀ s ∈ Ioc 0 θ, |H s| ≤ 2*M*sin s^2 + k * arcIntegral F s)
    (h₂ : ∀ s, FoldAngle s → |H s| ≤ 3*M) :
    |∫ s, H s ∂regularAngles b ν θ ε| ≤ (2+farCost θ)*M*b.betaTwo +
      (δ * (∫ s, G s ∂regularAngles b ν θ ε) + k^2/δ * ratioCost ν θ c C) := by
  let ρ := regularAngles b ν θ ε
  haveI : IsFiniteMeasure ρ := h.finite hε.1
  have hl : ρ ≤ angleMeasure b := regularAngles_le h.exponent.1 hε.1 _ _
  have ht : FoldAngle θ := h.angle
  have hn := farCost_nonneg θ
  have hi := (angular_triangle ρ θ hF).1.integrable_indicator measurableSet_Ioc
  have ha : Expected ρ (fun s => k * (Ioc 0 θ).indicator (arcIntegral F) s)
      (δ * (∫ s, G s ∂ρ) + k^2/δ * ratioCost ν θ c C) := by
    refine ⟨hi.const_mul _,?_⟩
    rw [integral_const_mul,integral_indicator measurableSet_Ioc]
    exact (h.arc_bound hε hδ hk hF hG.integrableOn hp hb).trans
      (add_le_add (mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hG (ae_of_all _ hg)) hδ.le) le_rfl)
  have hx := ((angular_expected hl).scale (show 0 ≤ (2+farCost θ)*M by positivity)).add ha
  refine abs_integral_le_integral_abs.trans (hx.mono_ae (show Measurable (fun s => |H s|) by fun_prop)
    (ae_of_all _ fun _ => abs_nonneg _) ?_).le
  filter_upwards [angular_range h.folded hl] with s hs
  exact angular_join ht hs hM (h₁ s) (h₂ s hs)

end FengWangKac.Boltzmann
