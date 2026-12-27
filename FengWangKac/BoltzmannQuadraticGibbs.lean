import FengWangKac.BoltzmannProductEnvelope
import FengWangKac.BoltzmannMeasureGibbs

/-! # The quadratic entropy estimate on the truncated region -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}
variable {ν : Measure (Fin n → α)} [IsProbabilityMeasure ν]
variable {U V W : (Fin n → α) → ℝ} {I : Finset (Fin n)}
variable {T R L K : ℝ}
open InformationTheory

def quadraticScale (A : ℝ) := pairScale (4*(envelopeCap A)^2)/2
def quadraticCost (A D : ℝ) := (D + (1+quadraticConstant)) / quadraticScale A

theorem quadraticScale_pos (A : ℝ) : 0 < quadraticScale A :=
  half_pos (pairScale_pos (by positivity))

theorem PowerWeight.localized_pairs (h : PowerWeight μ g p A) (hn : 2 ≤ n)
    (hc : Centered μ H) (hb : ProductBound H (envelope g T A)) :
    Expected (law μ n) ((region g T A univ).indicator
      (fun x => exp (quadraticScale A * |stat n H x|))) quadraticConstant := by
  have hA := zero_le_one.trans h.bound_one
  have he := h.envelope_moment T
  have hi := hb.total hc.measurable he
  have hr (x : Fin n → α) (hx : x ∈ region g T A univ) :
      (∑ i, rowSquare μ H (x i)) ≤ 4*(envelopeCap A)^2*n := by
    refine (sum_le_sum (fun i _ => (hb.row hc.measurable he (x i)).le)).trans ?_
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right (PowerWeight.envelope_sum hx)
      (envelopeCap_nonneg hA)).trans ?_
    linarith only [mul_nonneg (sq_nonneg (envelopeCap A)) (Nat.cast_nonneg (α := ℝ) n)]
  have hp (x : Fin n → α) (hx : x ∈ region g T A univ) (y) (hy : y ∈ region g T A univ) :
      pool H (x,y) ≤ 4*(envelopeCap A)^2*n^2 :=
    (hb.pool_bound (PowerWeight.envelope_sum hx) (PowerWeight.envelope_sum hy)).trans_eq (by ring)
  have hv : (envelopeCap A)^2 ≤ 4*(envelopeCap A)^2 := by
    linarith only [sq_nonneg (envelopeCap A)]
  obtain ⟨hu,hu'⟩ := localized_quadratic hc hn le_rfl (h.region_meas T univ)
    (h.region_probability (by omega) T univ) hi.integrable (hi.le.trans hv) hr hp
  exact ⟨hu,hu'⟩

theorem PowerWeight.quadratic_gibbs (h : PowerWeight μ g p A) (hn : 2 ≤ n)
    (hk : klDiv ν (law μ n) ≠ ∞)
    (hc : Centered μ H) (hb : ProductBound H (envelope g T A)) :
    Expected ν ((region g T A univ).indicator (fun x => |stat n H x|))
      (quadraticCost A (klDiv ν (law μ n)).toReal) := by
  have hm : Measurable (fun x : Fin n → α => |stat n H x|) := by
    have := hc.stat_meas (n := n) (N := n)
    fun_prop
  exact localized_gibbs hk (quadraticScale_pos A) (h.region_meas T univ) hm
    (fun _ => abs_nonneg _) (h.localized_pairs hn hc hb)

end FengWangKac.Boltzmann.Sums
