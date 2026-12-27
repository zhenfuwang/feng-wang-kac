import FengWangKac.BoltzmannConditionalRegion

/-! # Localized linear entropy bounds with coefficients on the complementary labels -/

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

structure ConditionalRow (μ : Measure α) (g : α → ℝ) (T A : ℝ) (I : Finset (Fin n))
    (l : (Fin n → α) → α → ℝ) : Prop where
  measurable : Measurable (fun z : (Fin n → α) × α => l z.1 z.2)
  fixed : ∀ x y, l (mix I x y) = l x
  zero : ∀ x, (∫ y, l x y ∂μ) = 0
  bound : ∀ x y, |l x y| ≤ envelope g T A y

variable {l : (Fin n → α) → α → ℝ}

omit [IsProbabilityMeasure μ] in
theorem ConditionalRow.mix_eq (hl : ConditionalRow μ g T A I l)
    (x y : Fin n → α) (s : ℝ) :
    (region g T A I).indicator (fun z => exp (s * rowScore I l z)) (mix I x y) =
      (region g T A I).indicator (fun z => exp (s / n * (∑ i ∈ I, l x (z i))^2)) y := by
  have hv (i) (hi : i ∈ I) : mix I x y i = y i := if_pos hi
  have hs : mix I x y ∈ region g T A I ↔ y ∈ region g T A I := by
    have he : lowEnergySum g T I (mix I x y) = lowEnergySum g T I y :=
      sum_congr rfl fun i hi => by rw [hv i hi]
    simp only [region,Set.mem_setOf_eq,he]
  by_cases hy : y ∈ region g T A I
  · rw [Set.indicator_of_mem (hs.mpr hy),Set.indicator_of_mem hy,rowScore,linearSquare,
      hl.fixed,div_eq_mul_inv,mul_assoc]
    have he : (∑ i ∈ I, l x (mix I x y i)) = ∑ i ∈ I, l x (y i) :=
      sum_congr rfl fun i hi => by rw [hv i hi]
    rw [he]
  rw [Set.indicator_of_notMem (mt hs.mp hy),Set.indicator_of_notMem hy]

theorem ConditionalRow.entropy (hl : ConditionalRow μ g T A I l)
    (h : PowerWeight μ g p A) (hn : 0 < n) (hk : klDiv ν (law μ n) ≠ ∞) :
    Expected ν ((region g T A I).indicator (rowScore I l))
      (linearCost A (klDiv ν (law μ n)).toReal) := by
  have hs := linearScale_pos (envelopeCap_nonneg (zero_le_one.trans h.bound_one))
  have hm := rowScore_meas I hl.measurable
  have hG := h.region_meas T I
  refine localized_gibbs hk hs hG hm (rowScore_nonneg _ _)
    (conditional_expected I ((measurable_const.mul hm).exp.indicator hG)
      (Set.indicator_nonneg (fun _ _ => (exp_pos _).le)) ?_)
  intro x
  simp_rw [hl.mix_eq]
  exact h.localized_row hn I (l := l x)
    (hl.measurable.comp (measurable_const.prodMk measurable_id)) (hl.zero x) (hl.bound x)

end FengWangKac.Boltzmann.Sums
