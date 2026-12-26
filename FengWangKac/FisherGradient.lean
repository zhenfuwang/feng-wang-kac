import FengWangKac.MomentCutoff
import FengWangKac.MomentEvolution
import FengWangKac.MomentTrace
import FengWangKac.HigherMaximum

/-!
# A gradient bound with explicit dependence on the density ceiling

Scaling both inequalities in the coupled maximum principle by K
retains the correct K³ cost for the squared gradient. The density
ceiling is needed only up to the observation time.
-/

noncomputable section
open Real Set
open scoped ContDiff

namespace FengWangKac
open Higher Bernstein Moment

variable {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame} {c C K : ℝ}

private theorem fisher_weight_le {χ : Velocity → ℝ} {x : Velocity} (hx : χ x ≤ 1)
    {X : ℝ} (hX : 0 ≤ X) {j : ℕ} (hj : j ≤ 6) :
    weightedCutoff 3 χ x * X ≤ X / bracket x ^ j := by
  have h := bracket_pos x
  rw [weightedCutoff,div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right (mul_le_of_le_one_left hX hx) (by positivity)).trans <|
    div_le_div_of_nonneg_left hX (by positivity)
    (pow_le_pow_right₀ (bracket_ge_one x) hj)

private theorem scaled_cost {B x : ℝ} (hB : 0 < B) (hc : 0 < c) (hK : 1 ≤ K) :
    max ((K * x) ^ 2) (B + (B+1)/(2*c/K) * (16 * π * K ^ 2)) +
        (B+1)/(2*c/K) * K^2 ≤
      (max (x ^ 2) (B + (B+1)/(2*c) * (16 * π)) + (B+1)/(2*c)) * K^3 := by
  have hk := zero_lt_one.trans_le hK
  rw [add_mul, max_mul_of_nonneg _ _ (by positivity : 0 ≤ K ^ 3)]
  apply add_le_add
  · apply max_le_max
    · rw [mul_pow, mul_comm (K ^ 2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK (by decide)) (sq_nonneg _)
    · rw [add_mul]
      apply add_le_add (le_mul_of_one_le_right hB.le (one_le_pow₀ hK))
      exact le_of_eq (by field_simp)
  · exact le_of_eq (by field_simp)

/-- A single constant works for every time horizon and every ceiling
K at least one. The coefficient bounds are fixed before choosing K. -/
theorem fisher_gradient_estimate (a : InitialBounds) (hC : 0 < C) (hc : 0 < c) :
    ∃ G > (0 : ℝ), ∀ K : ℝ, 1 ≤ K → ∀ T : ℝ, ∀ u σ, InitialDensity a (u 0) →
      IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      ContinuousOn (fun z : ℝ × Velocity => logHessian (u z.1) z.2) (Ici 0 ×ˢ univ) →
      (∀ t, 0 ≤ t → t ≤ T → ∀ v, u t v ≤ K) → (∀ t, 0 < t → Coefficients (u t) C c) →
      ∀ t, 0 ≤ t → t ≤ T → ∀ v, ‖gradient (u t) v‖ ≤ G * K * √K * bracket v ^ 3 := by
  obtain ⟨D,hD,hcut⟩ := gradient_cutoff hC
  let B := mainError C c 1 + D
  let M := max (a.L₁ ^ 2) (B + (B+1)/(2*c) * (16 * π)) + (B+1)/(2*c)
  have hB : 0 < B := by unfold B mainError; positivity
  have hM : 0 < M := add_pos_of_nonneg_of_pos
    ((sq_nonneg _).trans (le_max_left _ _)) (by positivity)
  refine ⟨√M,by positivity,?_⟩
  intro K hK T u σ hi h hs hh hu ha S hS hST v
  have hk := zero_lt_one.trans_le hK
  have hb : mainError C c K + D ≤ B * K := by
    unfold B mainError
    linarith only [le_mul_of_one_le_right
      (by positivity : 0 ≤ 3 * (C ^ 2 / c) + D) hK]
  have hp := h.positive_of_bounded_coefficients hi hC (fun t ht => (ha t ht).upper)
  have hg := continuousOn_absolute_gradient h hi hp hh
  obtain ⟨χ,hχ,hcompact,hr,hv,he⟩ := hcut v
  let φ := weightedCutoff 3 χ
  let Z := fun t x => φ x * gradientSquare (u t) x
  let W := fun t => effectiveGradient (u t)
  let V := fun t x => u t x * u t x
  have hφ : ContDiff ℝ ∞ φ := weightedCutoff_smooth 3 hχ
  have hz : ContinuousOn (Function.uncurry Z) (Ici 0 ×ˢ univ) :=
    (hφ.continuous.comp continuous_snd).continuousOn.mul (hg.norm.pow 2)
  have hd : ContinuousOn (Function.uncurry V) (Ici 0 ×ˢ univ) := h.continuous.mul h.continuous
  obtain ⟨R,hR⟩ := hcompact.isCompact.isBounded.subset_closedBall (0 : Velocity)
  have hzm : Z S v ≤ M * K ^ 3 := by
    refine le_trans ?_ (scaled_cost (x := a.L₁) hB hc hK)
    refine localized_estimate_scaled (r := fun _ => 1/K) (fun _ => by positivity)
      (Z := Z) (W := W) (V := V) (D := 16 * π * K ^ 2) (B := K^2)
      σ (fun _ _ => 0) hS hB.le (by positivity : 0 < 2*c/K)
      (sq_nonneg (K * a.L₁)) hz hd ?_ ?_
      ⟨R,?_⟩ ?_ ?_ ?_ ?_ ?_ v
    · intro t ht
      have hf : ContDiff ℝ ∞ (u t) := smooth_space hs ht
      have hn : (1+1 : WithTop ℕ∞) ≤ ∞ :=
        WithTop.coe_le_coe.mpr (show (1+1 : ℕ∞) ≤ ⊤ from le_top)
      exact ⟨(hφ.mul ((smooth_gradient hf).norm_sq ℝ)).of_le hn, (hf.mul hf).of_le hn⟩
    · intro t ht x
      have hg' : DifferentiableAt ℝ (fun s => gradientSquare (u s) x) t :=
        (time_gradient_diff hs ht x).hasDerivAt.norm_sq.differentiableAt
      exact ⟨hg'.const_mul _, (h.time t ht x).mul (h.time t ht x)⟩
    · intro t _ x hx
      have heq : χ x = 0 := by
        by_contra hn
        have hm := hR (subset_tsupport χ (show x ∈ Function.support χ from hn))
        rw [Metric.mem_closedBall,dist_zero_right] at hm
        exact hx.not_ge hm
      simp only [Z,φ,weightedCutoff,heq,zero_div,zero_mul]
    · intro x
      have hx := bracket_pos x
      refine (fisher_weight_le (hr x).2 (sq_nonneg _) (j := 2) (by decide)).trans ?_
      rw [div_le_iff₀ (by positivity)]
      simpa only [mul_pow] using
        pow_le_pow_left₀ (norm_nonneg _) (hi.absolute_gradient_bound (hu 0 le_rfl (hS.trans hST)) x) 2
    · intro t ht x
      exact ⟨mul_nonneg (h.nonneg t ht.1 x) (h.nonneg t ht.1 x), by
        rw [show V t x = u t x * u t x from rfl,← sq]
        exact pow_le_pow_left₀ (h.nonneg t ht.1 x) (hu t ht.1 (ht.2.trans hST) x) _⟩
    · intro t _ x
      exact fisher_weight_le (hr x).2 (sq_nonneg _) (by decide)
    · intro t ht x hx
      have hx' : 0 < χ x := lt_of_le_of_ne (hr x).1 fun hzero => by
        simp only [Z,φ,weightedCutoff,← hzero,zero_div,zero_mul,lt_self_iff_false] at hx
      have he' := he x (σ t x) (weightedCutoff_pos 3 hx') (fun p => by
        rw [h.factor t ht.1]
        exact (ha t ht.1).upper x p)
      have hn : 0 ≤ W t x :=
        div_nonneg (sq_nonneg _) (pow_nonneg (bracket_pos x).le _)
      have hl := localized_evolution h hs hc hk hD ht.1 (ha t ht.1) x
        (hu t ht.1.le (ht.2.trans hST) x) hχ hx' (hr x).2 he'
      refine hl.trans ((mul_le_mul_of_nonneg_right hb hn).trans ?_)
      rw [div_div_eq_mul_div, div_one, mul_right_comm B K]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hB.le) hk.le
    · intro t ht x
      refine (density_evolution h ht.1 (ha t ht.1) x
        (hu t ht.1.le (ht.2.trans hST) x)).trans_eq ?_
      unfold W
      field_simp
  have hbr := bracket_pos v
  change χ v / bracket v ^ 6 * ‖gradient (u S) v‖ ^ 2 ≤ M * K ^ 3 at hzm
  rw [hv,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)] at hzm
  apply le_of_sq_le_sq _ (by positivity)
  simp only [mul_pow, sq_sqrt hM.le, sq_sqrt hk.le, ← pow_mul]
  exact hzm.trans_eq (by ring)

end FengWangKac
