import FengWangKac.OrderedLogBounds
import FengWangKac.OrderedPropagation
import FengWangKac.HigherBernsteinNorm

/-!
# From ordered component bounds to normalized tensor bounds and back
-/

noncomputable section
open Real Set
open scoped ContDiff

namespace FengWangKac.Ordered
open HigherBernstein

variable {m : ℕ} {P K : ℝ} {u : ℝ → Velocity → ℝ} {t : ℝ}

def tensorBound (m : ℕ) (P : ℝ) : ℝ :=
  Fintype.card (Fin m → Fin 3) * P ^ 2

theorem tensorBound_nonneg (m : ℕ) (P : ℝ) : 0 ≤ tensorBound m P := by
  unfold tensorBound
  positivity

theorem DensityBounds.scaled_le (h : DensityBounds m P (u t))
    (hp : ∀ v, 0 < u t v) (v : Velocity) :
    scaled m u t v ≤ tensorBound m P := by
  have hv := bracket_pos v
  have hx := hp v
  rw [scaled,ratio,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ _I : Fin m → Fin 3, (P * bracket v ^ m * u t v) ^ 2 := by
      refine Finset.sum_le_sum fun I _ => ?_
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h.tuple m le_rfl I v) 2
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,tensorBound,Nat.mul_comm 2 m,pow_mul,mul_pow,mul_pow]
      ring

theorem top_of_scaled (hK : 0 ≤ K) (hp : ∀ v, 0 < u t v)
    (h : ∀ v, scaled m u t v ≤ K) (I : Word) (hi : I.length = m) (v : Velocity) :
    |partialD I (u t) v| ≤ √K * bracket v ^ m * u t v := by
  have hv := bracket_pos v
  have hx := hp v
  refine (word_le hi _ v).trans ((sqrt_le_iff.mpr ⟨by positivity,?_⟩))
  have he := h v
  rw [scaled,ratio,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)] at he
  rw [mul_pow,mul_pow,sq_sqrt hK]
  exact he.trans_eq (by rw [Nat.mul_comm 2 m,pow_mul])

end FengWangKac.Ordered
