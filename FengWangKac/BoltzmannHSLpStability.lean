import FengWangKac.BoltzmannHSLpResidual

/-! # Sharp comparison against regular reference trajectories at every initial time -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Decay

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



namespace Scheme

variable (S : Scheme b γ f)

theorem mixed_limit (M : ℝ) :
    Tendsto (fun n => mixedPrice (S.law n) γ M) atTop (𝓝 (mixedPrice b γ M)) := by
  have h := (S.small.mul_const (mixedPrice S.extra γ M)).const_add (mixedPrice b γ M)
  rw [zero_mul,add_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [mixedPrice]
  rw [(S.adds n).second]
  ring

theorem shift_path (n : ℕ) (hs : 0 ≤ s) (hT : 0 ≤ T) :
    ∃ L, Path (S.law n) (exponent γ n) (translateTime (S.path n) s) T L := by
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular n (s+T) (add_nonneg hs hT)
  have hp := regular_path hu (S.first_law n).folded (S.kinetic n)
  have hh := hp.shift hs (le_add_of_nonneg_right hT) (le_refl (s+T))
  rw [add_sub_cancel_left] at hh
  exact ⟨_,hh⟩

theorem comparison (hs : 0 ≤ s) (hq : Path b γ q T M) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T,
      velocityL1 (S.path n (s+t)) (q t) ≤
        (velocityL1 (S.path n s) (q 0) + ε*t) * exp (mixedPrice (S.law n) γ M*t) := by
  have hM := (hq.second 0 (left_mem_Icc.mpr hq.time)).nonneg
  filter_upwards [S.residual M hε] with n hn
  intro t ht
  obtain ⟨L,hu⟩ := S.shift_path n hs ht.1
  have hv := hq.restrict ht
  have hm (r) (hr : r ∈ Icc 0 t) :
      MixedBound (full (S.law n) (exponent γ n)) (q r) (mixedPrice (S.law n) γ M) := by
    intro g A hg
    exact (mixed (hv.second r hr) (hv.nonneg r hr) (S.first_law n).folded
      (S.kinetic n) g A hg).trans (mul_le_mul_of_nonneg_right
        (Stability.price_le (S.kinetic n) S.soft (exponent_range S.below n).1.le hM _)
        (integral_nonneg fun _ => abs_nonneg _))
  simpa only [translateTime,add_zero] using PairedLaws.estimate hu hv
    (S.first_law n).folded S.base.folded (S.kinetic n) S.soft
    (mixedPrice_nonneg _ _ hM) hm hε.le (fun r hr => hn _ (hv.second r hr) (hv.nonneg r hr))

namespace Limit

variable {S : Scheme b γ f} (h : S.Limit φ u)
include h

theorem distance (ht : 0 ≤ t) (hg : Integrable g) :
    Tendsto (fun n => velocityL1 (S.path (φ n) t) g) atTop (𝓝 (velocityL1 (u t) g)) := by
  have hh := ((embed_tendsto (seq := fun n => S.path (φ n) t)
    (fun n => (S.positive (φ n) ht).integrable) (h.density _ ht).integrable).mpr (h.strong t ht))
  simpa only [fun n => dist_embed (S.positive (φ n) ht).integrable hg,
    dist_embed (h.density _ ht).integrable hg] using hh.dist (tendsto_const_nhds (x := embed g))

theorem stability (hs : 0 ≤ s) (hq : Path b γ q T M) (ht : t ∈ Icc 0 T) :
    velocityL1 (u (s+t)) (q t) ≤ velocityL1 (u s) (q 0) * exp (mixedPrice b γ M*t) := by
  have hs₀ := h.distance hs (hq.integrable (left_mem_Icc.mpr hq.time))
  have hs₁ := h.distance (add_nonneg hs ht.1) (hq.integrable ht)
  have hc := Real.continuous_exp.continuousAt.tendsto.comp
    (((S.mixed_limit M).comp h.strict.tendsto_atTop).mul_const t)
  have hl := ((fraction_limit.mul_const t).const_add
    (velocityL1 (u s) (q 0))).mul_const (exp (mixedPrice b γ M*t))
  rw [zero_mul,add_zero] at hl
  refine ge_of_tendsto' hl fun j => le_of_tendsto_of_tendsto hs₁
    ((hs₀.add_const _).mul hc) ?_
  filter_upwards [h.strict.tendsto_atTop.eventually
    (S.comparison hs hq (fraction_range j).1)] with n hn
  exact hn t ht

end Limit
end Scheme

end Continuation.Viscosity
end FengWangKac.Boltzmann
