import FengWangKac.OrderedRatio
import FengWangKac.HigherScoreBasis

/-!
# The next derivative controlled by normalized dissipation

Split off the first index of an ordered tensor. For each remaining
word the extra derivative acts on the normalized entry and on the
density. The latter term contributes only the squared logarithmic
gradient times the lower-order ratio.
-/

noncomputable section
open Real Finset
open scoped ContDiff InnerProductSpace

namespace FengWangKac.Ordered

open Higher Bernstein

variable {m : ℕ} {f : Velocity → ℝ} {v : Velocity}

theorem entry_cons (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x)
    (i : Fin 3) (I : Fin m → Fin 3) (v : Velocity) :
    entry f (Fin.cons i I) v =
      scoreEntry f i v * entry f I v + ⟪gradient (entry f I) v,basis i⟫_ℝ := by
  have hd := hf.differentiable (by simp)
  have he : orderedD I f = fun x => f x * entry f I x :=
    funext fun x => (mul_div_cancel₀ _ (hp x).ne').symm
  change orderedD (Fin.cons i I) f v / f v = _
  rw [orderedD_cons,he,D_mul hd ((entry_smooth hf hp I).differentiable (by simp)),
    ← gradient_inner,gradient_eq_density_smul_logGradient hd hp,real_inner_smul_left,
    gradient_inner,div_eq_iff (hp v).ne',scoreEntry]
  ring

theorem ratio_le (m : ℕ) (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x) (v : Velocity) :
    ratio (m+1) f v ≤ 2 * bernsteinX f v * ratio m f v +
      2 * ∑ I : Fin m → Fin 3, ‖gradient (entry f I) v‖ ^ 2 := by
  let e : Fin 3 × (Fin m → Fin 3) ≃ (Fin (m+1) → Fin 3) := Fin.consEquiv (fun _ => Fin 3)
  simp only [ratio_eq (m+1)]
  rw [← Equiv.sum_comp e (fun I => entry f I v ^ 2),Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, ∑ I : Fin m → Fin 3, (2 * (scoreEntry f i v ^ 2 * entry f I v ^ 2) +
        2 * ⟪gradient (entry f I) v,basis i⟫_ℝ ^ 2) := by
      refine sum_le_sum fun i _ => sum_le_sum fun I _ => ?_
      change entry f (Fin.cons i I) v ^ 2 ≤ _
      rw [entry_cons hf hp]
      nlinarith only [sq_nonneg (scoreEntry f i v * entry f I v -
        ⟪gradient (entry f I) v,basis i⟫_ℝ)]
    _ = _ := by
      rw [sum_comm]
      simp only [ratio_eq,scoreEntry_sum,sum_add_distrib,← mul_sum,← sum_mul,basis_squares]
      ring

theorem energy_lower (m : ℕ) {S : DiffusionFrame} {c : ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x)
    (hc : 0 < c) (he : ∀ p, c / bracket v ^ 3 * ‖p‖ ^ 2 ≤ frameQuadratic S p) :
    c / bracket v ^ 3 * (ratio (m+1) f v - 2 * bernsteinX f v * ratio m f v) ≤
      2 * energy m S f v := by
  have hv := bracket_pos v
  have h₁ : ratio (m+1) f v - 2 * bernsteinX f v * ratio m f v ≤
      2 * ∑ I : Fin m → Fin 3, ‖gradient (entry f I) v‖ ^ 2 := by
    linarith only [ratio_le m hf hp v]
  apply (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ c / bracket v ^ 3)).trans
  rw [mul_left_comm,mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => he _) zero_le_two

theorem ratio_nonneg (m : ℕ) (f : Velocity → ℝ) (v : Velocity) : 0 ≤ ratio m f v := by
  rw [ratio_eq]
  exact sum_nonneg fun _ _ => sq_nonneg _

end FengWangKac.Ordered
