import FengWangKac.ShortLogMarginal
import FengWangKac.ShortLogSegments
import FengWangKac.ShortLogFixed
import FengWangKac.ShortMiddleBasic

/-! # Differentiating the fixed-scale test while holding the particle law fixed -/

noncomputable section
open MeasureTheory Real Finset Filter Set
open scoped Topology

namespace FengWangKac.ShortLog

open ShortHeat ShortTail

variable {N : ℕ} {D : Configuration N → ℝ} {g : Fin N → Velocity → ℝ}
  {u : ℝ → Velocity → ℝ} {a : InitialBounds} {α κ s t L T : ℝ}

theorem Samples.fixed_time (h : Samples D g α κ) (hα : 0 < α)
    (hu : LocalLandauInputs a u) (hs : 0 < s) (ht : 0 < t) :
    HasDerivAt (fun r => ∫ V, ShortPair.test (u r) s V * D V)
      (κ * ∑ i, ∫ v, rate (u t) (g i) s 0 v) t := by
  have hd : HasDerivAt (fun r => ∑ i, pairing (u r) (g i) s)
      (∑ i, ∫ v, rate (u t) (g i) s 0 v) t :=
    HasDerivAt.fun_sum (fun i _ => fixed_derivative hu (h.admissible i) hα hs ht)
  refine (hd.const_mul κ).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with r hr
  exact h.test hα hu hr hs

theorem time_test (hL : 0 < L) (hT : 0 < T) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ {a : InitialBounds}, a.L₀ = L →
      ∀ u, LocalLandauInputs a u → ∀ {n : ℕ}, 0 < n → ∀ {F : ℝ → Configuration n → ℝ},
      IsWeakKacSolution F → F 0 = tensorDensity (u 0) → ∀ {s : ℝ}, 0 < s → s ≤ T →
      3*s ≤ 1/(64*π*L) → ShortMiddle.TimeTest L u F s c C := by
  obtain ⟨A,hA,β,hβ,hm⟩ := samples hL
  obtain ⟨c,hc,B,hB,he⟩ := fixed_scale hL hβ hT
  refine ⟨c,hc,B*A,mul_pos hB hA,?_⟩
  intro a ha u hu n hn F hF h₀ r hr hrT ht t htime
  subst L
  let G := branch a.L₀ (F t)
  have hp : 0 < ∫ V, G V := (discarded_pos hn hu.initial).trans_eq
    (branch_mass hF hn hu.initial h₀ t htime.1).symm
  obtain ⟨g,hg⟩ := hm (dominated hF hn hu.initial (EventuallyEq.of_eq h₀) t htime.1)
    (Integrable.of_integral_ne_zero hp.ne') hp
  constructor
  · intro y hy
    exact (hg.fixed_time hβ hu hr (hr.trans_le hy.1)).continuousAt.continuousWithinAt
  intro y hy
  have hy₀ := hr.trans hy.1
  have hy₁ : y ≤ 1/(64*π*a.L₀) := hy.2.le.trans ((by linarith : 2*r ≤ 3*r).trans ht)
  obtain ⟨_,_,_,hf⟩ := growth hu hy₀
  refine ⟨_,hg.fixed_time hβ hu hr hy₀,?_⟩
  have hsum := sum_le_sum (s := univ) fun i _ =>
    he rfl u hu (g i) (hg.admissible i) hr hrT y hy₀ hy₁
  have hh := mul_le_mul_of_nonneg_left hsum (mul_pos (exp_pos (-2*(n:ℝ))) hA).le
  rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  simp only [hg.budget hβ (hf y hy₀ le_rfl) hr,← mul_sum]
  exact le_trans (le_of_eq (by ring)) hh

end FengWangKac.ShortLog
