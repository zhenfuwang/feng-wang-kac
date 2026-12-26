import FengWangKac.OrderedInitialData

/-!
# Removing the score drift from the top ordered tensor

Multiplication by the density converts the score operator to the
undrifted parabolic operator with a bounded reaction. This gives the
same operator for the top and lower terms in the initial comparison.
-/

noncomputable section
open Set Real
open scoped ContDiff

namespace FengWangKac.OrderedInitial
open Bernstein Higher Ordered

variable {m : ℕ} {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {χ : Velocity → ℝ} {t l L G C R : ℝ}

def top (m : ℕ) (χ : Velocity → ℝ) (u : ℝ → Velocity → ℝ) (t : ℝ) (v : Velocity) :=
  u t v * Ordered.weight m χ u t v

theorem top_eq (m : ℕ) (χ : Velocity → ℝ) (u : ℝ → Velocity → ℝ) (t : ℝ) (v : Velocity) :
    top m χ u t v = u t v * (χ v * scaled m u t v) := by
  rw [top,Ordered.weight_eq]

theorem top_continuous (m : ℕ) (hχ : ContDiff ℝ ∞ χ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hp : ∀ t, 0 < t → ∀ v, 0 < u t v) :
    ContinuousOn (Function.uncurry (top m χ u)) (Ioi 0 ×ˢ univ) :=
  hs.continuousOn.mul (((weightedCutoff_smooth m hχ).continuous.comp
    continuous_snd).continuousOn.mul (Ordered.ratio_continuous_positive m hs hp))

theorem weighted_regular (m : ℕ) (hχ : ContDiff ℝ ∞ χ)
    (h : IsClassicalLandauSolution u σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (ht : 0 < t) (hp : ∀ v, 0 < u t v) :
    ContDiff ℝ (1+1) (Ordered.weight m χ u t) ∧
      ∀ v, DifferentiableAt ℝ (fun s => Ordered.weight m χ u s v) t := by
  have hf : ContDiff ℝ ∞ (u t) := smooth_space hs ht
  have h₂ : (1+1 : WithTop ℕ∞) ≤ ∞ :=
    WithTop.coe_le_coe.mpr (show (1+1 : ℕ∞) ≤ ⊤ from le_top)
  refine ⟨((weightedCutoff_smooth m hχ).mul (Ordered.ratio_smooth m hf hp)).of_le h₂, fun v => ?_⟩
  exact (ratio_time m h hs ht hp v).const_mul _

private theorem operator_transfer {v : Velocity} {Q : ℝ} (hQ : 0 ≤ Q)
    (h : IsClassicalLandauSolution u σ) (ht : 0 < t) (hp : 0 < u t v)
    (h₁ : ContDiff ℝ (1+1) (Ordered.weight m χ u t))
    (h₂ : DifferentiableAt ℝ (fun s => Ordered.weight m χ u s v) t)
    (hu : u t v ≤ L) (hr : χ v ≤ 1)
    (hb : scoreOperator (σ t v) (logGradient (u t) v) (Ordered.weight m χ u) t v ≤
      Q * (scaled m u t v + 1)) :
    top m χ u t v ≤ L * scaled m u t v ∧
    scoreOperator (σ t v) 0 (top m χ u) t v ≤
      (L*Q + 8*π*L^2) * (scaled m u t v + 1) := by
  have hw := scaled_nonneg m u t v
  have hl := hp.trans_le hu
  have he : top m χ u t v ≤ L * scaled m u t v := by
    rw [top_eq]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hw hr) hp.le).trans
      (mul_le_mul_of_nonneg_right hu hw)
  refine ⟨he,?_⟩
  have hid : scoreOperator (σ t v) 0 (top m χ u) t v - 8 * π * u t v * top m χ u t v =
      u t v * scoreOperator (σ t v) (logGradient (u t) v) (Ordered.weight m χ u) t v := by
    simpa only [scoreOperator,top,higherOperator,frameBilinear,inner_zero_left,zero_mul,
      Finset.sum_const_zero,mul_zero,sub_zero] using
      h.higher_product (g := Ordered.weight m χ u) ht hp h₁ h₂
  have h₃ := (mul_le_mul_of_nonneg_left hb hp.le).trans
    (mul_le_mul_of_nonneg_right hu (by positivity))
  have h₄ := (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 8 * π * u t v)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu
      (by positivity : 0 ≤ 8*π)) (by positivity))
  linarith only [hid,h₃,h₄,show 0 ≤ π*L^2 by positivity]

theorem top_evolution (hm : 0 < m) {P U : ℝ} (hP : 0 < P) (hb : Differential m P u σ)
    (h : IsClassicalLandauSolution u σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hL : 0 < L) (hG : 0 ≤ G) (hC : 0 < C) (hR : 1 ≤ R)
    (hg : ∀ t, 0 ≤ t → t ≤ 1 → GaussianProfile l U (u t))
    (hgrad : ∀ t, 0 ≤ t → t ≤ 1 → ∀ v, ‖logGradient (u t) v‖ ≤ G * bracket v)
    (hu : ∀ t ∈ Icc (0:ℝ) 1, ∀ v, u t v ≤ L)
    (hS : ∀ t ∈ Ioc (0:ℝ) 1, ∀ v p, frameQuadratic (σ t v) p ≤ C / bracket v * ‖p‖^2) :
    ∃ M > (0:ℝ), ∀ t ∈ Ioc (0:ℝ) 1, ∀ v, 0 < top m (bernsteinCutoff R) u t v →
      top m (bernsteinCutoff R) u t v ≤ L * scaled m u t v ∧
      scoreOperator (σ t v) 0 (top m (bernsteinCutoff R) u) t v ≤ M * (scaled m u t v + 1) := by
  obtain ⟨n,hn,hr⟩ := Cutoff.radial
  let B := Cutoff.scale n m
  let D := Cutoff.cost B C G
  have hB : 1 ≤ B := Cutoff.scale_ge_one hn _
  have hD : 0 < D := Cutoff.cost_pos hB hC hG
  let χ := bernsteinCutoff R
  have hχ : ContDiff ℝ ∞ χ := bernsteinCutoff_smooth R
  have hwt : WeightEstimate m C G D (weightedCutoff m χ) :=
    ((hr R hR).all hn hχ m).estimate hB hC hG
  refine ⟨L*(P+9*D)+8*π*L^2,by positivity,?_⟩
  intro t ht v hv
  have hx : 0 < χ v := lt_of_le_of_ne (bernsteinCutoff_range R v).1 fun he => by
    change 0 < top m χ u t v at hv
    rw [top_eq,← he,zero_mul,mul_zero] at hv
    exact (lt_irrefl _) hv
  have hprofile := hg t ht.1.le ht.2
  have h₁ := weighted_regular m hχ h hs ht.1 hprofile.pos
  refine operator_transfer (Q := P+9*D) (by positivity) h ht.1 (hprofile.pos v)
    h₁.1 (h₁.2 v) (hu t ⟨ht.1.le,ht.2⟩ v) (bernsteinCutoff_range R v).2 ?_
  have he : 0 ≤ Ordered.energy m (σ t v) (u t) v :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn := div_nonneg (mul_nonneg (weightedCutoff_pos m hx).le he) zero_le_two
  refine (hb.localized hm h hs ht.1 hprofile.pos (hgrad t ht.1.le ht.2 v) hχ hx
    (bernsteinCutoff_range R v).2 hP.le hD.le hwt (hS t ht v)).trans ?_
  exact (add_le_of_nonpos_left (neg_nonpos.mpr hn)).trans
    (div_le_self (mul_nonneg (by positivity)
      (add_nonneg (scaled_nonneg _ _ _ _) zero_le_one)) (bracket_ge_one v))

end FengWangKac.OrderedInitial
