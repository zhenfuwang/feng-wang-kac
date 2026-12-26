import FengWangKac.HigherCutoffPowers
import FengWangKac.HigherCutoffProfile

/-!
# Higher-order cutoff estimates

The directional estimates are summed along the frozen frame columns.
Only the isotropic upper bound on the diffusion matrix is required.
One family of cutoffs works for every degree, with constants depending
on the degree but independent of the chosen point.
-/

noncomputable section
open Real Set Finset
open scoped InnerProductSpace ContDiff

namespace FengWangKac.Higher

namespace Cutoff

variable {j : ℕ} {C G M : ℝ} {χ : Velocity → ℝ} {v p : Velocity} {σ : DiffusionFrame}

private theorem trace_estimate
    (hu : ∀ w, frameQuadratic σ w ≤ C / bracket v * ‖w‖ ^ 2) :
    frameTrace σ ≤ 3 * C / bracket v := by
  rw [frameTrace_eq_sum_basis]
  calc
    _ ≤ ∑ _ : Fin 3, C / bracket v := by
      apply sum_le_sum
      intro i _
      simpa only [EuclideanSpace.norm_single,norm_one,one_pow,mul_one] using
        hu (EuclideanSpace.single i 1)
    _ = _ := by simp [mul_div_assoc]

private theorem Bounds.laplace (h : Bounds j M χ) (hm : 1 ≤ M) (hC : 0 < C)
    (hv : 0 < χ v) (ht : frameTrace σ ≤ 3 * C / bracket v) :
    |bracket v ^ (2*j) * bracket v * frameLaplacian σ (weightedCutoff j χ) v| ≤
      3 * M * C := by
  have hb := bracket_pos v
  have hM := zero_lt_one.trans_le hm
  let L := frameLaplacian σ (weightedCutoff j χ) v
  have ha : |bracket v ^ (2*j) * bracket v ^ 2 * L| ≤ M * frameTrace σ := by
    unfold L frameLaplacian frameTrace
    rw [mul_sum,mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => h.hessian v hv (σ k))
  calc
    _ ≤ |bracket v ^ (2*j) * bracket v * L| * bracket v :=
      le_mul_of_one_le_right (abs_nonneg _) (bracket_ge_one v)
    _ = |bracket v ^ (2*j) * bracket v ^ 2 * L| := by
      rw [show bracket v ^ (2*j) * bracket v ^ 2 * L =
        bracket v ^ (2*j) * bracket v * L * bracket v by ring,
        abs_mul _ (bracket v),abs_of_pos hb]
    _ ≤ M * frameTrace σ := ha
    _ ≤ M * (3 * C) := mul_le_mul_of_nonneg_left
      (ht.trans (div_le_self (by positivity) (bracket_ge_one v))) hM.le
    _ = _ := by ring

private theorem Bounds.drift (h : Bounds j M χ) (hm : 1 ≤ M) (hG : 0 ≤ G)
    (hv : 0 < χ v) (ht : frameTrace σ ≤ 3 * C / bracket v)
    (hp : ‖p‖ ≤ G * bracket v) :
    |bracket v ^ (2*j) * bracket v * frameBilinear σ p (_root_.gradient (weightedCutoff j χ) v)| ≤
      3 * G * M * C := by
  have hb := bracket_pos v
  have hM := zero_lt_one.trans_le hm
  calc
    _ ≤ G * bracket v * M * frameTrace σ := by
      unfold frameBilinear frameTrace
      rw [mul_sum,mul_sum]
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro k _
      rw [mul_left_comm,abs_mul]
      have hk := (abs_real_inner_le_norm p (σ k)).trans
        (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
      exact (mul_le_mul hk (h.gradient hm v hv (σ k)) (abs_nonneg _) (by positivity)).trans_eq
        (by ring)
    _ ≤ G * bracket v * M * (3 * C / bracket v) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by field_simp

private theorem Bounds.quadratic (h : Bounds j M χ) (hv : 0 < χ v)
    (σ : DiffusionFrame) :
    (bracket v ^ (2*j) * bracket v) ^ 2 *
      frameQuadratic σ (_root_.gradient (weightedCutoff j χ) v) ≤ M * χ v * frameTrace σ := by
  unfold frameQuadratic frameTrace
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro k _
  rw [← mul_pow]
  exact h.square v hv (σ k)

def cost (M C G : ℝ) := 3 * M * C + 2 * (3 * G * M * C)

theorem cost_pos (hm : 1 ≤ M) (hC : 0 < C) (hG : 0 ≤ G) : 0 < cost M C G := by
  have hM := zero_lt_one.trans_le hm
  unfold cost
  positivity

theorem Bounds.estimate (h : Bounds j M χ) (hm : 1 ≤ M) (hC : 0 < C) (hG : 0 ≤ G) :
    WeightEstimate j C G (cost M C G) (weightedCutoff j χ) := by
  intro v σ p hx hu hp
  have hb := bracket_pos v
  have hM := zero_lt_one.trans_le hm
  have hE : 0 < bracket v ^ (2*j) := by positivity
  have hv : 0 < χ v := by rw [← weightedCutoff_cancel j χ v]; exact mul_pos hE hx
  have ht := trace_estimate hu
  constructor
  · rw [pow_add,pow_one,le_div_iff₀' (by positivity)]
    set L := frameLaplacian σ (weightedCutoff j χ) v
    set B := frameBilinear σ p (_root_.gradient (weightedCutoff j χ) v)
    let F := bracket v ^ (2*j) * bracket v
    have hF : 0 < F := by unfold F; positivity
    calc
      _ = |F * L + 2 * (F * B)| := by
        rw [← mul_left_comm F 2 B,← mul_add,abs_mul,abs_of_pos hF]
      _ ≤ |F * L| + |2 * (F * B)| := abs_add_le _ _
      _ ≤ cost M C G := by
        rw [abs_mul (2 : ℝ),abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact add_le_add (h.laplace hm hC hv ht)
          (mul_le_mul_of_nonneg_left (h.drift hm hG hv ht hp) (by norm_num))
  · rw [pow_add,div_le_div_iff₀ hx (by positivity)]
    apply le_of_mul_le_mul_left _ hE
    let F := bracket v ^ (2*j)
    let Q := frameQuadratic σ (_root_.gradient (weightedCutoff j χ) v)
    calc
      _ = bracket v * ((F * bracket v) ^ 2 * Q) := by unfold F Q; ring
      _ ≤ bracket v * (M * χ v * (3 * C / bracket v)) :=
        mul_le_mul_of_nonneg_left ((h.quadratic hv σ).trans
          (mul_le_mul_of_nonneg_left ht (by positivity))) hb.le
      _ = F * (3 * M * C * weightedCutoff j χ v) := by
        rw [← weightedCutoff_cancel j χ v]
        unfold F
        field_simp
      _ ≤ F * (cost M C G * weightedCutoff j χ v) := by
        have hcost : 3 * M * C ≤ cost M C G := le_add_of_nonneg_right (by positivity)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcost hx.le) hE.le

end Cutoff

/-- The same constants work for the two families in Section 2.3. One may
choose the requested point before choosing the degree of differentiation. -/
theorem exists_weightedCutoff {C G : ℝ} (hC : 0 < C) (hG : 0 ≤ G) :
    ∃ D : ℕ → ℝ, (∀ j, 0 < D j) ∧
      (∀ j, WeightEstimate j C G (D j) (weightedCutoff j 1)) ∧
      ∀ v₀ : Velocity, ∃ χ : Velocity → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
        (∀ v, χ v ∈ Icc (0 : ℝ) 1) ∧ χ v₀ = 1 ∧
        ∀ j, WeightEstimate j C G (D j) (weightedCutoff j χ) := by
  obtain ⟨M,hm,hr⟩ := Cutoff.radial
  refine ⟨fun j => Cutoff.cost (Cutoff.scale M j) C G,
    fun j => Cutoff.cost_pos (Cutoff.scale_ge_one hm j) hC hG,?_,fun v₀ => ?_⟩
  · exact fun j => ((Cutoff.constant hm).all hm contDiff_const j).estimate
      (Cutoff.scale_ge_one hm j) hC hG
  · let R := 1 + ‖v₀‖
    have hR : 1 ≤ R := le_add_of_nonneg_right (norm_nonneg _)
    have hR' := zero_lt_one.trans_le hR
    exact ⟨bernsteinCutoff R,bernsteinCutoff_smooth R,bernsteinCutoff_compact hR',
      bernsteinCutoff_range R,bernsteinCutoff_one hR' (le_add_of_nonneg_left zero_le_one),
      fun j => ((hr R hR).all hm (bernsteinCutoff_smooth R) j).estimate
        (Cutoff.scale_ge_one hm j) hC hG⟩

end FengWangKac.Higher
