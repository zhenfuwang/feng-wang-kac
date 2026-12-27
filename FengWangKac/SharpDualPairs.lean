import FengWangKac.SharpGroupTest

/-! # From two disjoint samples to the ordered-pair sum

This identity is pointwise in the configuration. It does not require a
permutation-equivariant representative of the weak score.
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.DualFlux
open Ghost

variable {N n k : ℕ}

def totalPairs (T : Fin N → Fin N → ℝ) :=
  (∑ i, ∑ j ∈ univ.erase i, T i j) / ↑(N-1)

def crossPairs (e : Layout N n k) (T : Fin N → Fin N → ℝ) :=
  (∑ i, ∑ j, T (Layout.first e i) (Layout.second e j)) / n

theorem cross_sum (e : Layout N n k) (T : Fin N → Fin N → ℝ) :
    (↑N:ℝ)*↑(N-1) * (∑ σ : Relabel N, ∑ i, ∑ j,
      T (σ (Layout.first e i)) (σ (Layout.second e j))) =
      n*(n*(permCount N * (∑ i, ∑ j ∈ univ.erase i, T i j))) := by
  have h (i j : Fin n) := pair_average (Layout.disjoint e i j) T
  simp only [nsmul_eq_mul,Nat.cast_mul] at h
  rw [sum_comm,mul_sum]
  have hu (i : Fin n) : (↑N:ℝ)*↑(N-1) * (∑ σ : Relabel N, ∑ j,
      T (σ (Layout.first e i)) (σ (Layout.second e j))) =
      n*(permCount N * (∑ i, ∑ j ∈ univ.erase i, T i j)) := by
    rw [sum_comm,mul_sum]
    simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,permCount]
  simp only [hu,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem cross_average (hN : 2 ≤ N) (hn : 0 < n) (e : Layout N n k) (T : Fin N → Fin N → ℝ) :
    totalPairs T = ((N:ℝ)/n) * ((∑ σ : Relabel N, crossPairs (e.trans σ) T) / permCount N) := by
  have h₀ : 0 < N-1 := by omega
  have hp := permCount_pos N
  have h := cross_sum e T
  change (∑ i, ∑ j ∈ univ.erase i, T i j) / ↑(N-1) =
    ((N:ℝ)/n) * ((∑ σ : Relabel N, (∑ i, ∑ j,
      T (σ (Layout.first e i)) (σ (Layout.second e j))) / n) / permCount N)
  rw [← sum_div]
  field_simp
  linarith only [h]

structure IntegralBound (P T : Configuration N → ℝ) (B : ℝ) : Prop where
  int : Integrable (fun V => T V * P V)
  bound : |∫ V, T V * P V| ≤ B

theorem IntegralBound.mono {P T : Configuration N → ℝ} {B D : ℝ}
    (h : IntegralBound P T B) (hb : B ≤ D) : IntegralBound P T D :=
  ⟨h.int,h.bound.trans hb⟩

theorem IntegralBound.perm {P : Configuration N → ℝ} {B : ℝ}
    {T : Relabel N → Configuration N → ℝ} (h : ∀ σ, IntegralBound P (T σ) B) :
    IntegralBound P (fun V => (∑ σ, T σ V) / permCount N) B := by
  have hi := integrable_finset_sum univ fun σ _ => (h σ).int
  have hp := permCount_pos N
  constructor
  · simp_rw [div_mul_eq_mul_div,sum_mul]
    exact hi.div_const _
  · simp_rw [div_mul_eq_mul_div,sum_mul]
    rw [integral_div,integral_finset_sum _ fun σ _ => (h σ).int,abs_div,abs_of_pos hp,
      div_le_iff₀ hp]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun σ _ => (h σ).bound).trans_eq ?_)
    rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
    rfl

theorem total_of_cross {P : Configuration N → ℝ} {B : ℝ}
    {T : Configuration N → Fin N → Fin N → ℝ} (hN : 2 ≤ N) (hn : 0 < n) (hs : N ≤ 4*n)
    (e : Layout N n k) (h : ∀ d : Layout N n k, IntegralBound P (fun V => crossPairs d (T V)) B) :
    IntegralBound P (fun V => totalPairs (T V)) (4*B) := by
  have hi := IntegralBound.perm fun σ => h (e.trans σ)
  have hb := (abs_nonneg _).trans (h e).bound
  have hu : (N:ℝ) / n ≤ 4 := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hs)
  constructor
  · simp_rw [cross_average hN hn e,mul_assoc]
    exact hi.int.const_mul _
  · simp_rw [cross_average hN hn e,mul_assoc]
    rw [integral_const_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/n)]
    exact mul_le_mul hu hi.bound (abs_nonneg _) (by norm_num)

end FengWangKac.Sharp.DualFlux
