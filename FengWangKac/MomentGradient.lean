import FengWangKac.MomentCutoff
import FengWangKac.MomentEvolution
import FengWangKac.MomentTrace
import FengWangKac.HigherMaximum

/-!
# Absolute gradient estimate with polynomial growth

The weighted gradient and the bounded square of the density are
coupled at a maximum. Only the gradient term needs spatial localization.
-/

noncomputable section
open Real Set
open scoped ContDiff

namespace FengWangKac
open Higher Bernstein Moment

variable {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame} {c C K : ℝ}

private theorem gradient_weight_le {χ : Velocity → ℝ} {x : Velocity} (hx : χ x ≤ 1)
    {X : ℝ} (hX : 0 ≤ X) {j : ℕ} (hj : j ≤ 6) :
    weightedCutoff 3 χ x * X ≤ X / bracket x ^ j := by
  have h := bracket_pos x
  rw [weightedCutoff,div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right (mul_le_of_le_one_left hX hx) (by positivity)).trans <|
    div_le_div_of_nonneg_left hX (by positivity)
    (pow_le_pow_right₀ (bracket_ge_one x) hj)

theorem absolute_gradient_estimate (a : InitialBounds) (hC : 0 < C) (hc : 0 < c)
    (hK : 0 < K) :
    ∃ G > (0 : ℝ), ∀ u σ, InitialDensity a (u 0) → IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      ContinuousOn (fun z : ℝ × Velocity => logHessian (u z.1) z.2) (Ici 0 ×ˢ univ) →
      (∀ t, 0 ≤ t → ∀ v, u t v ≤ K) → (∀ t, 0 < t → Coefficients (u t) C c) →
      ∀ t, 0 ≤ t → ∀ v, ‖gradient (u t) v‖ ≤ G * bracket v ^ 3 := by
  obtain ⟨D,hD,hcut⟩ := gradient_cutoff hC
  let B := mainError C c K + D
  let I := (K * a.L₁) ^ 2
  let L := 16 * π * K ^ 3
  let M := max I (B + (B+1)/(2*c) * L) + (B+1)/(2*c) * K^2
  have hB : 0 < B := by unfold B mainError; positivity
  have hI : 0 ≤ I := sq_nonneg _
  have hL : 0 < L := by unfold L; positivity
  have hM : 0 < M := add_pos_of_nonneg_of_pos (hI.trans (le_max_left _ _)) (by positivity)
  refine ⟨√M,by positivity,?_⟩
  intro u σ hi h hs hh hu ha T hT v
  have hp := h.positive_of_bounded_coefficients hi hC (fun t ht => (ha t ht).upper)
  have hg := continuousOn_absolute_gradient h hi hp hh
  obtain ⟨χ,hχ,hk,hr,hv,he⟩ := hcut v
  let φ := weightedCutoff 3 χ
  let Z := fun t x => φ x * gradientSquare (u t) x
  let W := fun t => effectiveGradient (u t)
  let V := fun t x => u t x * u t x
  have hφ : ContDiff ℝ ∞ φ := weightedCutoff_smooth 3 hχ
  have hz : ContinuousOn (Function.uncurry Z) (Ici 0 ×ˢ univ) :=
    (hφ.continuous.comp continuous_snd).continuousOn.mul (hg.norm.pow 2)
  have hd : ContinuousOn (Function.uncurry V) (Ici 0 ×ˢ univ) := h.continuous.mul h.continuous
  obtain ⟨R,hR⟩ := hk.isCompact.isBounded.subset_closedBall (0 : Velocity)
  have hzm : Z T v ≤ M := by
    refine localized_estimate_scaled (r := fun _ => 1) (fun _ => zero_lt_one)
      (Z := Z) (W := W) (V := V) (D := L) (B := K^2)
      σ (fun _ _ => 0) hT hB.le (mul_pos zero_lt_two hc) hI hz hd ?_ ?_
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
      refine (gradient_weight_le (hr x).2 (sq_nonneg _) (j := 2) (by decide)).trans ?_
      rw [div_le_iff₀ (by positivity)]
      simpa only [I, mul_pow] using
        pow_le_pow_left₀ (norm_nonneg _) (hi.absolute_gradient_bound (hu 0 le_rfl) x) 2
    · intro t ht x
      exact ⟨mul_nonneg (h.nonneg t ht.1 x) (h.nonneg t ht.1 x), by
        rw [show V t x = u t x * u t x from rfl,← sq]
        exact pow_le_pow_left₀ (h.nonneg t ht.1 x) (hu t ht.1 x) _⟩
    · intro t _ x
      exact gradient_weight_le (hr x).2 (sq_nonneg _) (by decide)
    · intro t ht x hx
      have hx' : 0 < χ x := lt_of_le_of_ne (hr x).1 fun hzero => by
        simp only [Z,φ,weightedCutoff,← hzero,zero_div,zero_mul,lt_self_iff_false] at hx
      have he' := he x (σ t x) (weightedCutoff_pos 3 hx') (fun p => by
        rw [h.factor t ht.1]
        exact (ha t ht.1).upper x p)
      rw [div_one]
      exact (localized_evolution h hs hc hK hD ht.1 (ha t ht.1) x (hu t ht.1.le x)
        hχ hx' (hr x).2 he').trans (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right zero_le_one) hB.le)
    · intro t ht x
      rw [div_one]
      exact density_evolution h ht.1 (ha t ht.1) x (hu t ht.1.le x)
  have hbr := bracket_pos v
  change χ v / bracket v ^ 6 * ‖gradient (u T) v‖ ^ 2 ≤ M at hzm
  rw [hv,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)] at hzm
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt hM.le,← pow_mul]
  exact hzm

end FengWangKac
