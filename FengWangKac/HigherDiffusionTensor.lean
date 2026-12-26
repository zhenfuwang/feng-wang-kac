import FengWangKac.HigherDiffusion
import FengWangKac.LandauBilinear

/-!
# The Euclidean tensor norm in Lemma 2.7

The derivative tensor includes both matrix indices and every ordered
tuple of derivative indices. Its norm is taken directly on the
convolution of the Coulomb matrix with the density.
-/

noncomputable section

open Real Finset

namespace FengWangKac
open Higher HigherDiffusion

/-- Euclidean norm of the order-k derivative tensor of the diffusion matrix. -/
def landauDerivativeNorm (k : ℕ) (f : Velocity → ℝ) (v : Velocity) : ℝ :=
  √(∑ i : Fin 3, ∑ j : Fin 3,
    orderedSquare k (fun x => landauBilinear f x (basis i) (basis j)) v)

variable {A α : ℝ}

private theorem tensor_count (k : ℕ) (x : ℝ) :
    (∑ _ : Fin 3, ∑ _ : Fin 3, ∑ _ : Fin k → Fin 3, x ^ 2) = 3 ^ (k+2) * x ^ 2 := by
  simp only [sum_const, card_univ, Fintype.card_fin, Fintype.card_fun, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, pow_add]
  ring

/-- Lemma 2.7 in Euclidean tensor norm. A single constant works for the
whole range of orders, irrespective of the choice of diffusion frame. -/
theorem landau_higher_derivative (m : ℕ) (hA : 0 < A) (hα : 0 < α) :
    ∃ C > (0 : ℝ), ∀ {f : Velocity → ℝ} {σ : Velocity → DiffusionFrame},
      Data m A α f → (∀ x p, frameQuadratic (σ x) p = landauQuadratic f x p) →
      ∀ k, 0 < k → k ≤ m → ∀ v,
        landauDerivativeNorm k f v ≤ C / bracket v ^ (k+1) := by
  obtain ⟨B,hB,hb⟩ := landau_higher_entries m hA hα
  refine ⟨√(3 ^ (m+2)) * B, by positivity, ?_⟩
  intro f σ h hσ k hk hm v
  obtain ⟨K,hK⟩ := h.weight (by omega : 0 < m) (fun _ => 0)
  rw [orderedD_zero] at hK
  have he (i j : Fin 3) : (fun x => landauBilinear f x (basis i) (basis j)) = entries σ i j := by
    funext x
    simp only [entries, Bernstein.frame_polarize, hσ, hK.bilinear_polarization]
  have hv := bracket_pos v
  have hp : 0 ≤ B / bracket v ^ (k+1) := by positivity
  have hu := (hb h hσ).2 k hk hm
  unfold landauDerivativeNorm
  simp_rw [he, orderedSquare]
  have hs := tensor_count k (B / bracket v ^ (k+1))
  refine (Real.sqrt_le_sqrt (le_trans ?_ hs.le)).trans ?_
  · exact sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun J _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hu J i j v) _
  · rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hp, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
      (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hm 2))) hp

end FengWangKac
