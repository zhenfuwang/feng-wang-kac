import FengWangKac.BoltzmannLowRegion
import FengWangKac.BoltzmannSelectedLinear

/-! # A common envelope for the centered truncated kernel and the linear corrections -/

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

def envelope (g : α → ℝ) (T A : ℝ) (x : α) := lowWeight g T x + A
def envelopeCap (A : ℝ) := 2*(4*A+A^2)

theorem envelopeCap_nonneg (hA : 0 ≤ A) : 0 ≤ envelopeCap A := by
  unfold envelopeCap; positivity

namespace PowerWeight

omit [IsProbabilityMeasure μ] in
theorem envelope_meas (h : PowerWeight μ g p A) (T : ℝ) : Measurable (envelope g T A) :=
  (h.low_meas T).add measurable_const

theorem envelope_pos (h : PowerWeight μ g p A) (T : ℝ) (x : α) :
    0 < envelope g T A x :=
  add_pos_of_nonneg_of_pos (h.low_bound T x).1 (zero_lt_one.trans_le h.bound_one)

omit [MeasurableSpace α] in
theorem envelope_square (g : α → ℝ) (T A : ℝ) (x : α) :
    envelope g T A x ^ 2 ≤ 2*(lowWeight g T x ^ 2 + A^2) := by
  unfold envelope
  nlinarith only [sq_nonneg (lowWeight g T x - A)]

theorem envelope_moment (h : PowerWeight μ g p A) (T : ℝ) :
    Expected μ (fun x => envelope g T A x ^ 2) (envelopeCap A) := by
  have hh := ((h.low_sq T).add (Expected.const μ (A^2))).scale zero_le_two
  exact (hh.mono ((h.envelope_meas T).pow_const 2) (fun _ => sq_nonneg _)
    (envelope_square g T A)).trans (by unfold envelopeCap; linarith only [h.bound_one])

omit [MeasurableSpace α] in
theorem envelope_sum {x : Fin n → α} (hx : x ∈ region g T A I) :
    (∑ i ∈ I, envelope g T A (x i)^2) ≤ envelopeCap A*n := by
  have hh : (I.card:ℝ) ≤ n := by exact_mod_cast (show I.card ≤ n by simpa using card_le_univ I)
  refine (sum_le_sum (fun i _ => envelope_square g T A (x i))).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,envelopeCap]
  change (∑ i ∈ I, lowWeight g T (x i)^2) ≤ 4*A*n at hx
  linarith only [hx,mul_le_mul_of_nonneg_right hh (sq_nonneg A)]

theorem localized_row (h : PowerWeight μ g p A) (hn : 0 < n) (I : Finset (Fin n))
    {l : α → ℝ} (hm : Measurable l) (hz : (∫ y, l y ∂μ) = 0)
    (he : ∀ y, |l y| ≤ envelope g T A y) :
    Expected (law μ n) ((region g T A I).indicator
      (fun x => exp (linearScale (envelopeCap A) / n * (∑ i ∈ I, l (x i))^2))) linearConstant := by
  have hs (y) : l y ^ 2 ≤ envelope g T A y ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (he y) 2
  have hu := (h.envelope_moment T).mono (hm.pow_const 2) (fun _ => sq_nonneg _) hs
  exact selected_linear hn I (h.region_meas T I) (h.region_probability hn T I) hm hu.integrable
    hz hu.le fun x hx => (sum_le_sum (fun i _ => hs (x i))).trans (envelope_sum hx)

end PowerWeight

end FengWangKac.Boltzmann.Sums
