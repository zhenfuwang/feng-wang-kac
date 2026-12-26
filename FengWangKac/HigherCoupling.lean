import FengWangKac.HigherMaximum
import FengWangKac.HigherLocalized

/-!
# Pairing the first and second derivative estimates

The first derivative is already controlled by Section 2.2. Its
dissipation offsets the uncut Hessian term in the localized inequality.
-/

noncomputable section
open Real Set
open scoped ContDiff

namespace FengWangKac.Higher

variable {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {χ : Velocity → ℝ} {C D c G I : ℝ}

def weightedHessian (χ : Velocity → ℝ) (u : ℝ → Velocity → ℝ) (t : ℝ) (v : Velocity) :=
  weightedCutoff 2 χ v * hessianRatio (u t) v

def weightedScore (u : ℝ → Velocity → ℝ) (t : ℝ) (v : Velocity) :=
  weightedCutoff 1 1 v * bernsteinX (u t) v

theorem weightedHessian_eq (χ : Velocity → ℝ) (u : ℝ → Velocity → ℝ) (t : ℝ) (v : Velocity) :
    weightedHessian χ u t v = χ v * (hessianRatio (u t) v / bracket v ^ 4) := by
  unfold weightedHessian weightedCutoff
  rw [div_mul_eq_mul_div, mul_div_assoc]

theorem ratio_nonnegative (f : Velocity → ℝ) (v : Velocity) :
    0 ≤ hessianRatio f v :=
  div_nonneg (hessian_nonneg _ _) (sq_nonneg _)

theorem weightedScore_range {f : ℝ → Velocity → ℝ} {t : ℝ} {v : Velocity}
    (hg : ‖logGradient (f t) v‖ ≤ G * bracket v) :
    weightedScore f t v ∈ Icc (0 : ℝ) (G^2) := by
  change 1 / bracket v ^ 2 * ‖logGradient (f t) v‖ ^ 2 ∈ Icc (0 : ℝ) (G^2)
  have hv := bracket_pos v
  refine ⟨by positivity, ?_⟩
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hg 2

theorem coupled_hessian (h : IsClassicalLandauSolution u σ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hp : ∀ t, 0 < t → ∀ v, 0 < u t v)
    (hscore : ContinuousOn (fun z : ℝ × Velocity => logGradient (u z.1) z.2) (Ici 0 ×ˢ univ))
    (hratio : ContinuousOn (fun z : ℝ × Velocity => hessianRatio (u z.1) z.2) (Ici 0 ×ˢ univ))
    (hgrad : ∀ t, 0 ≤ t → ∀ v, ‖logGradient (u t) v‖ ≤ G * bracket v)
    (hC : 0 ≤ C) (hc : 0 < c) (hI : 0 ≤ I)
    (hinit : ∀ v, hessianRatio (u 0) v / bracket v ^ 4 ≤ I)
    (hχ : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) (hr : ∀ v, χ v ∈ Icc (0 : ℝ) 1)
    (htop : ∀ t, 0 < t → ∀ v, 0 < χ v →
      scoreOperator (σ t v) (logGradient (u t) v) (weightedHessian χ u) t v ≤
        C * (hessianRatio (u t) v / bracket v ^ 4 + 1) / bracket v)
    (hlow : ∀ t, 0 < t → ∀ v,
      scoreOperator (σ t v) (logGradient (u t) v) (weightedScore u) t v ≤
        (-c * (hessianRatio (u t) v / bracket v ^ 4) + D) / bracket v)
    (T : ℝ) (hT : 0 ≤ T) (v : Velocity) (hv : χ v = 1) :
    hessianRatio (u T) v / bracket v ^ 4 ≤ max I (C + (C+1)/c * D) + (C+1)/c * G^2 := by
  let Z := weightedHessian χ u
  let V := weightedScore u
  let W := fun t x => hessianRatio (u t) x / bracket x ^ 4
  have h₂ := weightedCutoff_smooth 2 hχ
  have h₁ := weightedCutoff_smooth 1 (χ := 1) contDiff_const
  have hz : ContinuousOn (Function.uncurry Z) (Ici 0 ×ˢ univ) :=
    (h₂.continuous.comp continuous_snd).continuousOn.mul hratio
  have hw : ContinuousOn (Function.uncurry V) (Ici 0 ×ˢ univ) :=
    (h₁.continuous.comp continuous_snd).continuousOn.mul (hscore.norm.pow 2)
  have hle (t : ℝ) (x : Velocity) : Z t x ≤ W t x := by
    rw [show Z = weightedHessian χ u from rfl, weightedHessian_eq]
    exact mul_le_of_le_one_left (div_nonneg (ratio_nonnegative _ _) (by positivity)) (hr x).2
  have he : Z T v = W T v := by
    unfold Z W
    rw [weightedHessian_eq,hv,one_mul]
  change W T v ≤ _
  rw [← he]
  obtain ⟨R,hR⟩ := hk.isCompact.isBounded.subset_closedBall (0 : Velocity)
  refine localized_estimate (Z := Z) (V := V) (W := W) σ (fun t => logGradient (u t))
    hT hC hc hI hz hw ?_ ?_ ⟨R,?_⟩ (fun x => (hle 0 x).trans (hinit x))
    (fun t ht x => weightedScore_range (hgrad t ht.1 x)) (fun t _ => hle t)
    ?_ (fun t ht => hlow t ht.1) v
  · intro t ht
    have hf : ContDiff ℝ ∞ (u t) := Bernstein.smooth_space hu ht
    have hg : ContDiff ℝ ∞ (bernsteinX (u t)) := Bernstein.smooth_space ((smooth_score hu hp).norm_sq ℝ) ht
    have hh : (1+1 : WithTop ℕ∞) ≤ ∞ :=
      WithTop.coe_le_coe.mpr (show (1+1 : ℕ∞) ≤ ⊤ from le_top)
    exact ⟨(h₂.mul (ratio_smooth hf (hp t ht))).of_le hh,
      (h₁.mul hg).of_le hh⟩
  · intro t ht x
    have dh : DifferentiableAt ℝ (fun s => hessianRatio (u s) x) t :=
      (square_time hu ht x).div ((h.time t ht x).pow 2) (pow_ne_zero _ (hp t ht x).ne')
    have di : DifferentiableAt ℝ (fun s : ℝ => (s,x)) t := by fun_prop
    have dg : DifferentiableAt ℝ (fun s => bernsteinX (u s) x) t :=
      ((Bernstein.smooth_at ((smooth_score hu hp).norm_sq ℝ) ht x).differentiableAt (by simp)).comp t (f := fun s => (s,x)) di
    exact ⟨dh.const_mul _, dg.const_mul _⟩
  · intro t _ x hx
    have hzero : χ x = 0 := by
      by_contra hn
      have hmem := hR (subset_tsupport χ (show x ∈ Function.support χ from hn))
      rw [Metric.mem_closedBall,dist_zero_right] at hmem
      exact hx.not_ge hmem
    simp only [Z, weightedHessian_eq, hzero, zero_mul]
  · intro t ht x hpos
    have hχx : 0 < χ x := lt_of_le_of_ne (hr x).1 fun heq => by
      simp only [Z, weightedHessian_eq, ← heq, zero_mul, lt_self_iff_false] at hpos
    exact htop t ht.1 x hχx

end FengWangKac.Higher
