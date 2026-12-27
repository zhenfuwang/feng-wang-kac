import FengWangKac.BoltzmannExpected
import FengWangKac.BoltzmannPairVariance

/-! # Single-site and joint moment hypotheses for multiplicative kernels -/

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

structure PowerWeight (μ : Measure α) (g : α → ℝ) (p A : ℝ) : Prop where
  power : 2 < p
  measurable : Measurable g
  one : ∀ x, 1 ≤ g x
  moment : Expected μ (fun x => g x ^ p) A

def Joint (ν : Measure (Fin n → α)) (g : α → ℝ) (p A : ℝ) :=
  ∀ I : Finset (Fin n), Expected ν (fun X => ∏ i ∈ I, g (X i) ^ p) (A^I.card)

namespace PowerWeight

theorem bound_one (h : PowerWeight μ g p A) : 1 ≤ A := by
  have hp (x) : 1 ≤ g x ^ p := one_le_rpow (h.one x) (by linarith only [h.power])
  exact (show (1:ℝ) = ∫ _ : α, (1:ℝ) ∂μ by simp).le.trans
    ((integral_mono (integrable_const _) h.moment.integrable hp).trans h.moment.le)

omit [IsProbabilityMeasure μ] in
theorem nonneg (h : PowerWeight μ g p A) (x) : 0 ≤ g x := zero_le_one.trans (h.one x)

omit [IsProbabilityMeasure μ] in
theorem sq_le (h : PowerWeight μ g p A) (x) : g x ^ 2 ≤ g x ^ p := by
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_le (h.one x) h.power.le

omit [IsProbabilityMeasure μ] in
theorem sq_bound (h : PowerWeight μ g p A) : Expected μ (fun x => g x ^ 2) A :=
  h.moment.mono (h.measurable.pow_const 2) (fun _ => sq_nonneg _) h.sq_le

omit [IsProbabilityMeasure μ] in
theorem bound (h : PowerWeight μ g p A) : Expected μ g A :=
  h.sq_bound.mono h.measurable h.nonneg (fun x => by nlinarith [h.one x])

omit [IsProbabilityMeasure μ] in
theorem memLp (h : PowerWeight μ g p A) : MemLp g 2 μ :=
  (memLp_two_iff_integrable_sq h.measurable.aestronglyMeasurable).mpr h.sq_bound.integrable

end PowerWeight

omit [IsProbabilityMeasure ν] in
theorem Joint.single (hj : Joint ν g p A) (i : Fin n) :
    Expected ν (fun x => g (x i) ^ p) A := by simpa using hj {i}

omit [IsProbabilityMeasure ν] in
theorem Joint.pair (hj : Joint ν g p A) {i j : Fin n} (hij : i ≠ j) :
    Expected ν (fun x => g (x i) ^ p * g (x j) ^ p) (A^2) := by
  simpa [hij] using hj {i,j}

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] in
theorem Joint.square (hj : Joint ν g p A) (h : PowerWeight μ g p A) (i : Fin n) :
    Expected ν (fun x => g (x i) ^ 2) A :=
  (hj.single i).mono ((h.measurable.comp (measurable_pi_apply i)).pow_const 2)
    (fun _ => sq_nonneg _) (fun x => h.sq_le (x i))

end FengWangKac.Boltzmann.Sums
