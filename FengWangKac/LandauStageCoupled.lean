import FengWangKac.LandauStageLocalizedHessian

/-! # A finite-interval comparison from a one-sided Hessian trace -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V S : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {σ₀ : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Stage
open Cut
variable {Z : Extraction a B T f}

variable {I G D : ℝ} {χ : Velocity → ℝ}

theorem coupled_hessian_of_trace (h : Flow S u σ)
    (htrace : HessianRatioTrace u I)
    (hgrad : ∀ t, 0 < t → t ≤ T → ∀ v, ‖logGradient (u t) v‖ ≤ G * bracket v)
    (hC : 0 ≤ C) (hc : 0 < c) (hI : 0 ≤ I)
    (hχ : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) (hr : ∀ v, χ v ∈ Icc (0 : ℝ) 1)
    (htop : ∀ t, 0 < t → t ≤ T → ∀ v, 0 < χ v →
      scoreOperator (σ t v) (logGradient (u t) v) (weightedHessian χ u) t v ≤
        C * (hessianRatio (u t) v / bracket v ^ 4 + 1) / bracket v)
    (hlow : ∀ t, 0 < t → t ≤ T → ∀ v,
      scoreOperator (σ t v) (logGradient (u t) v) (weightedScore u) t v ≤
        (-c * (hessianRatio (u t) v / bracket v ^ 4) + D) / bracket v)
    (hT : 0 < T) (v : Velocity) (hv : χ v = 1) :
    hessianRatio (u T) v / bracket v ^ 4 ≤ max I (C + (C+1)/c * D) + (C+1)/c * G^2 := by
  have hu := h.smooth
  have hp := fun t (ht : 0 < t) => h.pos t ht.le
  let Z := weightedHessian χ u
  let V := weightedScore u
  let W := fun t x => hessianRatio (u t) x / bracket x ^ 4
  have h₂ := weightedCutoff_smooth 2 hχ
  have h₁ := weightedCutoff_smooth 1 (χ := 1) contDiff_const
  have hz : ContinuousOn (Function.uncurry Z) (Ioi 0 ×ˢ univ) :=
    (h₂.continuous.comp continuous_snd).continuousOn.mul (ratio_continuous_positive hu hp)
  have hw : ContinuousOn (Function.uncurry V) (Ioi 0 ×ˢ univ) :=
    (h₁.continuous.comp continuous_snd).continuousOn.mul ((smooth_score hu hp).continuousOn.norm.pow 2)
  have hle (t : ℝ) (x : Velocity) : Z t x ≤ W t x := by
    rw [show Z = weightedHessian χ u from rfl, weightedHessian_eq]
    exact mul_le_of_le_one_left (div_nonneg (ratio_nonnegative _ _) (by positivity)) (hr x).2
  have he : Z T v = W T v := by
    unfold Z W
    rw [weightedHessian_eq,hv,one_mul]
  change W T v ≤ _
  rw [← he]
  obtain ⟨R,hR⟩ := hk.isCompact.isBounded.subset_closedBall (0 : Velocity)
  have hzero (t : ℝ) (x : Velocity) (hx : R < ‖x‖) : Z t x = 0 := by
    have hh : χ x = 0 := by
      by_contra hn
      have hmem := hR (subset_tsupport χ (show x ∈ Function.support χ from hn))
      rw [Metric.mem_closedBall,dist_zero_right] at hmem
      exact hx.not_ge hmem
    simp only [Z, weightedHessian_eq, hh, zero_mul]
  obtain ⟨δ,hδ,hi⟩ := htrace R
  have ha : 0 < min δ T := lt_min hδ hT
  have hstart (x : Velocity) : Z (min δ T) x ≤ I := by
    rcases le_or_gt ‖x‖ R with hx | hx
    · exact (hle _ _).trans (hi _ ha (min_le_left _ _) x hx)
    · rw [hzero _ _ hx]
      exact hI
  refine localized_estimate_from_positive (Z := Z) (V := V) (W := W) σ
    (fun t => logGradient (u t)) hC hc hI hz hw ?_ ?_ ⟨R,fun t _ => hzero t⟩
    ⟨_,⟨ha,min_le_right _ _⟩,hstart⟩ (fun t ht x => weightedScore_range (hgrad t ht.1 ht.2 x))
    (fun t _ => hle t) ?_ (fun t ht => hlow t ht.1 ht.2) v
  · intro t ht
    have hf : ContDiff ℝ ∞ (u t) := Bernstein.smooth_space hu ht
    have hg : ContDiff ℝ ∞ (bernsteinX (u t)) :=
      Bernstein.smooth_space ((smooth_score hu hp).norm_sq ℝ) ht
    have hh : (1+1 : WithTop ℕ∞) ≤ ∞ :=
      WithTop.coe_le_coe.mpr (show (1+1 : ℕ∞) ≤ ⊤ from le_top)
    exact ⟨(h₂.mul (ratio_smooth hf (hp t ht))).of_le hh, (h₁.mul hg).of_le hh⟩
  · intro t ht x
    have dh : DifferentiableAt ℝ (fun s => hessianRatio (u s) x) t :=
      (square_time hu ht x).div ((h.time t ht x).pow 2) (pow_ne_zero _ (hp t ht x).ne')
    have di : DifferentiableAt ℝ (fun s : ℝ => (s,x)) t := by fun_prop
    have dg : DifferentiableAt ℝ (fun s => bernsteinX (u s) x) t :=
      ((Bernstein.smooth_at ((smooth_score hu hp).norm_sq ℝ) ht x).differentiableAt
        (by simp)).comp t (f := fun s => (s,x)) di
    exact ⟨dh.const_mul _, dg.const_mul _⟩
  · intro t ht x hpos
    have hχx : 0 < χ x := lt_of_le_of_ne (hr x).1 fun heq => by
      simp only [Z, weightedHessian_eq, ← heq, zero_mul, lt_self_iff_false] at hpos
    exact htop t ht.1 ht.2 x hχx

end Stage

end Landau

end FengWangKac
