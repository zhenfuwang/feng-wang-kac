import FengWangKac.HigherTraceCoupling
import FengWangKac.HigherCutoff

/-!
# Removing the score drift from the localized Hessian

Multiplication by the density converts the score operator to the
undrifted parabolic operator with a bounded reaction. This gives the
same operator for the top and lower terms in the initial comparison.
-/

noncomputable section
open Set Real
open scoped ContDiff

namespace FengWangKac.InitialSecond
open Bernstein Higher

variable {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {χ : Velocity → ℝ} {t l L G C R : ℝ}

def top (χ : Velocity → ℝ) (u : ℝ → Velocity → ℝ) (t : ℝ) (v : Velocity) :=
  u t v * weightedHessian χ u t v

def uncut (u : ℝ → Velocity → ℝ) (t : ℝ) (v : Velocity) :=
  hessianRatio (u t) v / bracket v^4

theorem top_eq (χ : Velocity → ℝ) (u : ℝ → Velocity → ℝ) (t : ℝ) (v : Velocity) :
    top χ u t v = u t v * (χ v * uncut u t v) := by
  rw [top,weightedHessian_eq]
  rfl

theorem uncut_nonneg (u : ℝ → Velocity → ℝ) (t : ℝ) (v : Velocity) :
    0 ≤ uncut u t v :=
  div_nonneg (ratio_nonnegative _ _) (by positivity)

theorem top_continuous (hχ : ContDiff ℝ ∞ χ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hp : ∀ t, 0 < t → ∀ v, 0 < u t v) :
    ContinuousOn (Function.uncurry (top χ u)) (Ioi 0 ×ˢ univ) :=
  hs.continuousOn.mul (((weightedCutoff_smooth 2 hχ).continuous.comp
    continuous_snd).continuousOn.mul (ratio_continuous_positive hs hp))

theorem weighted_regular (hχ : ContDiff ℝ ∞ χ)
    (h : IsClassicalLandauSolution u σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (ht : 0 < t) (hp : ∀ v, 0 < u t v) :
    ContDiff ℝ (1+1) (weightedHessian χ u t) ∧
      ∀ v, DifferentiableAt ℝ (fun s => weightedHessian χ u s v) t := by
  have hf : ContDiff ℝ ∞ (u t) := smooth_space hs ht
  have h₂ : (1+1 : WithTop ℕ∞) ≤ ∞ :=
    WithTop.coe_le_coe.mpr (show (1+1 : ℕ∞) ≤ ⊤ from le_top)
  refine ⟨((weightedCutoff_smooth 2 hχ).mul (ratio_smooth hf hp)).of_le h₂, fun v => ?_⟩
  have dh : DifferentiableAt ℝ (fun s => hessianRatio (u s) v) t :=
    (square_time hs ht v).div ((h.time t ht v).pow 2) (pow_ne_zero _ (hp v).ne')
  exact dh.const_mul _

private theorem operator_transfer {v : Velocity} {Q : ℝ} (hQ : 0 ≤ Q)
    (h : IsClassicalLandauSolution u σ) (ht : 0 < t) (hp : 0 < u t v)
    (h₁ : ContDiff ℝ (1+1) (weightedHessian χ u t))
    (h₂ : DifferentiableAt ℝ (fun s => weightedHessian χ u s v) t)
    (hu : u t v ≤ L) (hr : χ v ≤ 1)
    (hb : scoreOperator (σ t v) (logGradient (u t) v) (weightedHessian χ u) t v ≤
      Q * (uncut u t v + 1)) :
    top χ u t v ≤ L * uncut u t v ∧
    scoreOperator (σ t v) 0 (top χ u) t v ≤
      (L*Q + 8*π*L^2) * (uncut u t v + 1) := by
  have hw := uncut_nonneg u t v
  have hl := hp.trans_le hu
  have he : top χ u t v ≤ L * uncut u t v := by
    rw [top_eq]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hw hr) hp.le).trans
      (mul_le_mul_of_nonneg_right hu hw)
  refine ⟨he,?_⟩
  have hid : scoreOperator (σ t v) 0 (top χ u) t v - 8 * π * u t v * top χ u t v =
      u t v * scoreOperator (σ t v) (logGradient (u t) v) (weightedHessian χ u) t v := by
    simpa only [scoreOperator,top,higherOperator,frameBilinear,inner_zero_left,zero_mul,
      Finset.sum_const_zero,mul_zero,sub_zero] using
      h.higher_product (g := weightedHessian χ u) ht hp h₁ h₂
  have h₃ := (mul_le_mul_of_nonneg_left hb hp.le).trans
    (mul_le_mul_of_nonneg_right hu (by positivity))
  have h₄ := (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 8 * π * u t v)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu
      (by positivity : 0 ≤ 8*π)) (by positivity))
  linarith only [hid,h₃,h₄,show 0 ≤ π*L^2 by positivity]

theorem top_evolution (h : IsClassicalLandauSolution u σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hl : 0 < l) (hL : 0 < L) (hG : 0 ≤ G) (hC : 0 < C) (hR : 1 ≤ R)
    (hg : ∀ t, 0 ≤ t → t ≤ 1 → GaussianProfile l L (u t))
    (hgrad : ∀ t, 0 ≤ t → t ≤ 1 → ∀ v, ‖logGradient (u t) v‖ ≤ G * bracket v)
    (hu : ∀ t ∈ Icc (0:ℝ) 1, ∀ v, u t v ≤ L)
    (hS : ∀ t ∈ Ioc (0:ℝ) 1, ∀ v p, frameQuadratic (σ t v) p ≤ C / bracket v * ‖p‖^2) :
    ∃ M > (0:ℝ), ∀ t ∈ Ioc (0:ℝ) 1, ∀ v, 0 < top (bernsteinCutoff R) u t v →
      top (bernsteinCutoff R) u t v ≤ L * uncut u t v ∧
      scoreOperator (σ t v) 0 (top (bernsteinCutoff R) u) t v ≤ M * (uncut u t v + 1) := by
  obtain ⟨P,hP,hb⟩ := localized_hessian_of_gaussian hl hL hG
  obtain ⟨m,hm,hr⟩ := Cutoff.radial
  let B := Cutoff.scale m 2
  let D := Cutoff.cost B C G
  have hB : 1 ≤ B := Cutoff.scale_ge_one hm _
  have hD : 0 < D := Cutoff.cost_pos hB hC hG
  let χ := bernsteinCutoff R
  have hχ : ContDiff ℝ ∞ χ := bernsteinCutoff_smooth R
  have hwt : WeightEstimate 2 C G D (weightedCutoff 2 χ) :=
    ((hr R hR).all hm hχ 2).estimate hB hC hG
  refine ⟨L*(P+9*D)+8*π*L^2,by positivity,?_⟩
  intro t ht v hv
  have hx : 0 < χ v := lt_of_le_of_ne (bernsteinCutoff_range R v).1 fun he => by
    change 0 < top χ u t v at hv
    rw [top_eq,← he,zero_mul,mul_zero] at hv
    exact (lt_irrefl _) hv
  have hprofile := hg t ht.1.le ht.2
  have h₁ := weighted_regular hχ h hs ht.1 hprofile.pos
  refine operator_transfer (Q := P+9*D) (by positivity) h ht.1 (hprofile.pos v)
    h₁.1 (h₁.2 v) (hu t ⟨ht.1.le,ht.2⟩ v) (bernsteinCutoff_range R v).2 ?_
  have he : 0 ≤ hessianEnergy (σ t v) (u t) v :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn := div_nonneg (mul_nonneg (weightedCutoff_pos 2 hx).le he) zero_le_two
  refine (hb u σ h hs t ht.1 hprofile (hgrad t ht.1.le ht.2) v χ C D hχ hx
    (bernsteinCutoff_range R v).2 hD.le hwt (hS t ht v)).trans ?_
  exact (add_le_of_nonpos_left (neg_nonpos.mpr hn)).trans
    (div_le_self (mul_nonneg (by positivity)
      (add_nonneg (uncut_nonneg _ _ _) zero_le_one)) (bracket_ge_one v))

end FengWangKac.InitialSecond
