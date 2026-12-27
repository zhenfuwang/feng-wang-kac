import FengWangKac.BoltzmannSmallStatistic

/-! # Deterministic bounds for the large square and the exceptional region -/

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

def largePair (H : α × α → ℝ) (g : α → ℝ) (T : ℝ) (z : α × α) :=
  if g z.1 ≤ T then 0 else H z - retained H g T z

theorem normalization_le (hn : 2 ≤ n) : 0 ≤ ((n:ℝ)-1)⁻¹ ∧ ((n:ℝ)-1)⁻¹ ≤ 2*(n:ℝ)⁻¹ := by
  have hh : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hk : 0 < (n:ℝ)-1 := by linarith
  exact ⟨by positivity,by field_simp; linarith⟩

omit [MeasurableSpace α] in
theorem ProductBound.coarse (hb : ProductBound H g) (hn : 2 ≤ n) (x : Fin n → α) :
    |stat n H x| ≤ 2*(n:ℝ)⁻¹ * (∑ i, g (x i))^2 := by
  have hh := normalization_le hn
  rw [stat,abs_mul,abs_of_nonneg hh.1]
  refine mul_le_mul hh.2 ?_ (abs_nonneg _) (by positivity)
  unfold pairSum pairs
  rw [pow_two,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  split
  · exact hb _ _
  rw [abs_zero]
  exact (abs_nonneg _).trans (hb _ _)

namespace MultKernel

omit [IsProbabilityMeasure μ] in
theorem largePair_bound (h : MultKernel μ g p A H) (T : ℝ) :
    ProductBound (largePair H g T) (highWeight g T) := by
  intro x y
  unfold largePair highWeight
  dsimp
  by_cases hx : g x ≤ T
  · simp [hx]
  rw [if_neg hx,if_neg hx]
  exact h.discarded_bound T x y

omit [IsProbabilityMeasure μ] in
theorem large_stat (h : MultKernel μ g p A H) (hn : 2 ≤ n) (T : ℝ) (x : Fin n → α) :
    |stat n (largePair H g T) x| ≤ 2*massCost g T x :=
  ((h.largePair_bound T).coarse hn x).trans_eq (mul_assoc _ _ _)

omit [IsProbabilityMeasure μ] in
theorem small_coarse (h : MultKernel μ g p A H) (hn : 2 ≤ n) (hT : 0 < T)
    (ht : T^2 ≤ n) (x : Fin n → α) :
    |stat n (smallPair H g T) x| ≤ 2*(n:ℝ)^2 := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : (∑ i, lowWeight g T (x i)) ≤ n*T := by
    have hh (i : Fin n) (_ : i ∈ univ) : lowWeight g T (x i) ≤ T := by
      unfold lowWeight; split <;> linarith
    simpa using sum_le_sum hh
  have hb : ProductBound (smallPair H g T) (lowWeight g T) := h.smallPair_bound T
  refine (hb.coarse hn x).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg (fun i _ => (h.low_bound T (x i)).1)) he 2)
    (by positivity : 0 ≤ 2*(n:ℝ)⁻¹)).trans ?_
  rw [mul_pow]
  field_simp
  linarith

end MultKernel

end FengWangKac.Boltzmann.Sums
