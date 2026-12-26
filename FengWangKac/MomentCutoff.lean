import FengWangKac.HigherCutoff

/-!
# Localizing the absolute gradient with a bounded diffusion matrix

For this preliminary estimate the matrix has no assumed decay.
The cutoff is the spatial weight of degree six times a compact bump.
-/

noncomputable section
open Real Set
open scoped ContDiff

namespace FengWangKac.Moment
open Higher

theorem gradient_cutoff {C : ℝ} (hC : 0 < C) :
    ∃ D > (0 : ℝ), ∀ v : Velocity, ∃ χ : Velocity → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ χ v = 1 ∧
      ∀ x S, 0 < weightedCutoff 3 χ x → (∀ p, frameQuadratic S p ≤ C * ‖p‖ ^ 2) →
        let φ := weightedCutoff 3 χ
        |frameLaplacian S φ x + 2 * frameBilinear S 0 (gradient φ x)| +
          8 * (frameQuadratic S (gradient φ x) / φ x) ≤ D / bracket x ^ 6 := by
  obtain ⟨M,hm,hr⟩ := Cutoff.radial
  let L := Cutoff.scale M 3
  have hl : 1 ≤ L := Cutoff.scale_ge_one hm 3
  let D := 3 * L * C
  have hd : 0 < D := by have := zero_lt_one.trans_le hl; unfold D; positivity
  refine ⟨9 * D,by positivity,fun v => ?_⟩
  let R := 1 + ‖v‖
  have hR : 1 ≤ R := le_add_of_nonneg_right (norm_nonneg _)
  have hR' := zero_lt_one.trans_le hR
  refine ⟨bernsteinCutoff R,bernsteinCutoff_smooth R,bernsteinCutoff_compact hR',
    bernsteinCutoff_range R,bernsteinCutoff_one hR' (le_add_of_nonneg_left zero_le_one),?_⟩
  intro x S hx hs
  have hb := bracket_pos x
  have h := ((hr R hR).all hm (bernsteinCutoff_smooth R) 3).estimate hl (mul_pos hC hb)
    (le_refl 0) x S 0 hx (by rw [mul_div_cancel_right₀ _ hb.ne']; exact hs) (by simp)
  have hh : Cutoff.cost L (C * bracket x) 0 = D * bracket x := by
    unfold Cutoff.cost D
    ring
  rw [hh] at h
  dsimp only
  refine (add_le_add h.1 (mul_le_mul_of_nonneg_left h.2 (by norm_num : (0 : ℝ) ≤ 8))).trans ?_
  have hd' : D * bracket x / bracket x ^ (2 * 3 + 3) ≤ D * bracket x / bracket x ^ (2 * 3 + 1) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (bracket_ge_one x) (by decide))
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd' (by norm_num : (0 : ℝ) ≤ 8))).trans_eq ?_
  norm_num
  field_simp
  ring

end FengWangKac.Moment
