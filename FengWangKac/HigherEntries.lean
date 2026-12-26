import FengWangKac.HigherContraction

/-!
# Polarization of the differentiated diffusion matrix

For the coordinate Leibniz rule in Lemma 2.8 only the quadratic forms
need to be differentiated. The estimates do not require a differentiable
choice of a square root of the convolved coefficient.
-/

noncomputable section
open Real

namespace FengWangKac.Higher
open Bernstein

variable {σ : Velocity → DiffusionFrame} {C : ℝ}

private theorem D_polarization {f g h : Velocity → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (hh : Differentiable ℝ h)
    (q : Velocity) :
    D q (fun x => (f x - g x - h x) / 2) = fun x => (D q f x - D q g x - D q h x) / 2 := by
  funext x
  have he := (((hf x).hasFDerivAt.sub (hg x).hasFDerivAt).sub
    (hh x).hasFDerivAt).const_mul ((2 : ℝ)⁻¹)
  simp only [Pi.sub_apply] at he
  simp only [D, div_eq_inv_mul, he.fderiv, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, smul_eq_mul]

private theorem partial_formula
    (hd : ∀ r, Differentiable ℝ (fun x => frameQuadratic (σ x) r))
    (q : Velocity) (i j : Fin 3) :
    partialEntries q (entries σ) i j = fun x =>
      (D q (fun y => frameQuadratic (σ y) (basis i + basis j)) x -
       D q (fun y => frameQuadratic (σ y) (basis i)) x -
       D q (fun y => frameQuadratic (σ y) (basis j)) x) / 2 := by
  change D q (fun x => frameBilinear (σ x) (basis i) (basis j)) = _
  simp_rw [frame_polarize]
  exact D_polarization (hd _) (hd _) (hd _) q

theorem partial_regular (hd : ∀ r, Differentiable ℝ (fun x => frameQuadratic (σ x) r))
    (hd' : ∀ r q, Differentiable ℝ (D q (fun x => frameQuadratic (σ x) r)))
    (q : Velocity) : regular (partialEntries q (entries σ)) := by
  intro i j
  rw [partial_formula hd]
  simp_rw [div_eq_mul_inv]
  exact (((hd' (basis i + basis j) q).sub (hd' (basis i) q)).sub (hd' (basis j) q)).mul_const ((2 : ℝ)⁻¹)

/-- The first directional derivative of an entry has inverse-square decay. -/
theorem first_entry_bound (hd : ∀ r, Differentiable ℝ (fun x => frameQuadratic (σ x) r))
    (hC : 0 < C)
    (hb : ∀ v p q, |D q (fun x => frameQuadratic (σ x) p) v| ≤
      C / bracket v ^ 2 * ‖p‖ ^ 2 * ‖q‖)
    (v q : Velocity) (i j : Fin 3) :
    |partialEntries q (entries σ) i j v| ≤
      3 * C / bracket v ^ 2 * ‖q‖ := by
  rw [partial_formula hd, abs_div,
    abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have he (i : Fin 3) : ‖basis i‖ = 1 := by simp [basis]
  have hs : ‖basis i + basis j‖ ≤ 2 := by
    simpa [he,one_add_one_eq_two] using norm_add_le (basis i) (basis j)
  have hv := bracket_pos v
  have h₁ := hb v (basis i + basis j) q
  have h₂ := hb v (basis i) q
  have h₃ := hb v (basis j) q
  rw [he i] at h₂
  rw [he j] at h₃
  have h₄ : C / bracket v ^ 2 * ‖basis i + basis j‖ ^ 2 * ‖q‖ ≤
      C / bracket v ^ 2 * 2 ^ 2 * ‖q‖ := by gcongr
  rw [div_le_iff₀ zero_lt_two, mul_div_assoc]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add ((abs_sub _ _).trans (add_le_add (h₁.trans h₄) h₂)) h₃).trans_eq ?_
  ring

/-- Each second directional derivative of an entry has cubic decay. -/
theorem second_entry_bound (hd : ∀ r, Differentiable ℝ (fun x => frameQuadratic (σ x) r))
    (hd' : ∀ r q, Differentiable ℝ (D q (fun x => frameQuadratic (σ x) r)))
    (hC : 0 < C)
    (hb : ∀ v p q r, |D r (D q (fun x => frameQuadratic (σ x) p)) v| ≤
      C / bracket v ^ 3 * ‖p‖ ^ 2 * ‖q‖ * ‖r‖)
    (v q r : Velocity) (i j : Fin 3) :
    |partialEntries r (partialEntries q (entries σ)) i j v| ≤
      3 * C / bracket v ^ 3 * ‖q‖ * ‖r‖ := by
  change |D r (partialEntries q (entries σ) i j) v| ≤ _
  rw [partial_formula hd, D_polarization (hd' _ q) (hd' _ q) (hd' _ q), abs_div,
    abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have he (i : Fin 3) : ‖basis i‖ = 1 := by simp [basis]
  have hs : ‖basis i + basis j‖ ≤ 2 := by
    simpa [he,one_add_one_eq_two] using norm_add_le (basis i) (basis j)
  have hv := bracket_pos v
  have h₁ := hb v (basis i + basis j) q r
  have h₂ := hb v (basis i) q r
  have h₃ := hb v (basis j) q r
  rw [he i] at h₂
  rw [he j] at h₃
  have h₄ : C / bracket v ^ 3 * ‖basis i + basis j‖ ^ 2 * ‖q‖ * ‖r‖ ≤
      C / bracket v ^ 3 * 2 ^ 2 * ‖q‖ * ‖r‖ := by gcongr
  rw [div_le_iff₀ zero_lt_two, mul_div_assoc]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add ((abs_sub _ _).trans (add_le_add (h₁.trans h₄) h₂)) h₃).trans_eq ?_
  ring

end FengWangKac.Higher
