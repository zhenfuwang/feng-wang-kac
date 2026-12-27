import FengWangKac.BoltzmannCrossKernel

/-! # A normalized linear statistic on the labels opposite a cut -/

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

def massOn (g : α → ℝ) (T : ℝ) (I : Finset (Fin n)) (x : Fin n → α) :=
  ∑ i ∈ I, highWeight g T (x i)

def crossLinear (μ : Measure α) (H : α × α → ℝ) (g : α → ℝ) (T : ℝ)
    (I : Finset (Fin n)) (x : Fin n → α) (y : α) :=
  (∑ i ∈ I, crossResidual μ H g T (x i,y)) / (1+massOn g T I x)

def crossScore (μ : Measure α) (H : α × α → ℝ) (g : α → ℝ) (T : ℝ)
    (I : Finset (Fin n)) := rowScore Iᶜ (crossLinear μ H g T I)

omit [IsProbabilityMeasure μ] in
theorem PowerWeight.mass_range (h : PowerWeight μ g p A) (T : ℝ)
    (I : Finset (Fin n)) (x : Fin n → α) :
    0 ≤ massOn g T I x ∧ massOn g T I x ≤ largeMass g T x :=
  ⟨sum_nonneg fun i _ => (h.high_bound T (x i)).1,
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (h.high_bound T (x i)).1)⟩

theorem MultKernel.cross_linear (h : MultKernel μ g p A H) (hT : 0 < T)
    (hb : tailMean T p A ≤ A) (I : Finset (Fin n)) :
    ConditionalRow μ g T A Iᶜ (crossLinear μ H g T I) where
  measurable := by
    have hm := h.high_meas T
    have hr := h.cross_residual_meas T
    unfold crossLinear massOn
    fun_prop
  fixed x y := by
    have he (i) (hi : i ∈ I) : mix Iᶜ x y i = x i := by simp [mix,hi]
    funext w
    unfold crossLinear massOn
    have hh : (∑ i ∈ I, highWeight g T (mix Iᶜ x y i)) = ∑ i ∈ I, highWeight g T (x i) :=
      sum_congr rfl fun i hi => by rw [he i hi]
    rw [hh]
    exact congrArg (fun a => a / _) (sum_congr rfl (fun i hi => by rw [he i hi]))
  zero x := by
    unfold crossLinear
    rw [integral_div,integral_finset_sum _ (fun i _ => (h.residual_zero T (x i)).1)]
    simp only [fun y => (h.residual_zero T y).2,sum_const_zero,zero_div]
  bound x y := by
    have hp := (h.mass_range T I x).1
    have hu := h.envelope_pos T y
    unfold crossLinear
    rw [abs_div,abs_of_pos (by positivity : 0 < 1+massOn g T I x),
      div_le_iff₀ (by positivity)]
    refine (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum (fun i _ => h.residual_bound hT hb (x i) y)).trans ?_)
    rw [← sum_mul]
    change massOn g T I x * envelope g T A y ≤ _
    linarith only [hu]

end FengWangKac.Boltzmann.Sums
