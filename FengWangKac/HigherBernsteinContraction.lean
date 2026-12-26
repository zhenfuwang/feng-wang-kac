import FengWangKac.HigherBernsteinNorm
import FengWangKac.Flux

/-!
# Bounds on differentiated contractions

A single derivative on the matrix leaves m+1 derivatives on the density.
For all other distributions the available density derivatives have order
at most m. The calculation uses only the quadratic decay common to all
positive orders of the matrix derivatives.
-/

noncomputable section
open Real

namespace FengWangKac.HigherBernstein.Bounds
open Higher Bernstein

variable {m : ℕ} {A B G P c : ℝ} {f : Velocity → ℝ} {σ : Velocity → DiffusionFrame}
variable (h : Bounds m A B G P c f σ)

include h

theorem jet_bound {I : Word} (hp : 0 < I.length) (hl : I.length ≤ m)
    (v : Velocity) (i j : Fin 3) :
    |jet (entries σ) I i j v| ≤ A / bracket v ^ 2 := by
  unfold jet
  rw [← orderedD_get]
  exact (h.coefficient _ hp hl _ _ _ _).trans
    (div_le_div_of_nonneg_left h.a_pos.le (pow_pos (bracket_pos _) _)
      (pow_le_pow_right₀ (bracket_ge_one v) (by omega)))

theorem derivative_bound {I : Word} (hi : I.length < m) (v : Velocity) (i j : Fin 3) :
    |D (basis i) (D (basis j) (partialD I f)) v| ≤
      (1 + G + P) * (bracket v ^ 2 * scale m c (σ v) f v) := by
  have hv := bracket_pos v
  have h1 := bracket_ge_one v
  have hg := h.g_nonneg
  have hp := h.p_pos
  have hs := h.scale_nonneg v
  have hf := h.pos v
  obtain ⟨ht,hx,hf'⟩ := h.scale_parts v
  have hx' := (div_le_iff₀ hv).mp hx
  have hy : bracket v ≤ bracket v ^ 2 := le_self_pow₀ h1 (by decide)
  by_cases htop : (j :: I).length = m
  · calc
      _ ≤ _ := h.top htop i v
      _ ≤ bracket v ^ 2 * scale m c (σ v) f v +
          (scale m c (σ v) f v * bracket v) * (G * bracket v) :=
        add_le_add ht (mul_le_mul_of_nonneg_right hx' (by positivity))
      _ = (1 + G) * (bracket v ^ 2 * scale m c (σ v) f v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hp.le) (by positivity)
  have hm : (i :: j :: I).length ≤ m := by
    simp only [List.length_cons] at htop ⊢
    omega
  rcases hm.eq_or_lt with he|he
  · calc
      _ ≤ _ := word_le he f v
      _ ≤ _ := hx'
      _ ≤ scale m c (σ v) f v * bracket v ^ 2 := mul_le_mul_of_nonneg_left hy hs
      _ = bracket v ^ 2 * scale m c (σ v) f v := mul_comm _ _
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith only [hp,hg])
  · calc
      _ ≤ _ := h.prior_word he v
      _ ≤ P * bracket v ^ (m-1) * f v := by
        apply mul_le_mul_of_nonneg_right _ hf.le
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) hp.le
      _ = P * (bracket v ^ (m-1) * f v) := mul_assoc _ _ _
      _ ≤ (1 + G + P) * (bracket v ^ 2 * scale m c (σ v) f v) :=
        mul_le_mul (le_add_of_nonneg_left (by positivity))
          (hf'.trans (le_mul_of_one_le_left hs (h1.trans hy))) (by positivity) (by positivity)

theorem contraction_bound {J I : Word} (hp : 0 < J.length)
    (hl : J.length + I.length = m) (v : Velocity) :
    |contract (jet (entries σ) J) (partialD I f) v| ≤
      9 * A * (1 + G + P) * scale m c (σ v) f v := by
  apply (frozen_bound (h.jet_bound hp (by omega) v)
    (h.derivative_bound (I := I) (by omega) v)).trans
  have hv := bracket_pos v
  apply le_of_eq
  field_simp

end FengWangKac.HigherBernstein.Bounds
