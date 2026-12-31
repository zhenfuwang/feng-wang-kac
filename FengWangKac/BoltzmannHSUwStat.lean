import FengWangKac.BoltzmannHSUwTruncate

/-! # Variance and moment comparison for the generator normalization -/
noncomputable section
open MeasureTheory Real Finset Filter
open scoped ENNReal Topology
namespace FengWangKac.Boltzmann.Continuation.Fluctuation
open Sharp Sharp.Rosenthal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {H : α × α → ℝ} {m r n : ℕ} {f g : α → ℝ}
  {w v z a b c d s t B C D K R M : ℝ}
variable {G : α × α → ℝ} {δ ε : ℝ}
open Sums

variable {G : α × α → ℝ} {δ ε : ℝ}

omit [MeasurableSpace α] in
theorem twice_pairSum (hs : ∀ x y, H (x,y) = H (y,x)) (X : Fin n → α) :
    2 * Sums.pairSum H X = offDiagonal H X := by
  let A := fun i j => if j ≠ i then H (X i,X j) else 0
  have ha (i j) : A j i = A i j := by simp [A,eq_comm,hs (X j) (X i)]
  have hp : Sums.pairSum H X = pairs A :=
    pairs_agree (fun i j hij => by simp [A,hij.ne'])
  rw [hp,twice_pairs _ ha (fun i => by simp [A]),offDiagonal]
  refine sum_congr rfl fun i _ => ?_
  have he : univ.erase i = univ.filter (fun j => j ≠ i) := by ext; simp
  rw [he,sum_filter]

omit [MeasurableSpace α] in
theorem stat_bound (hn : 2 ≤ n) (hs : ∀ x y, H (x,y) = H (y,x)) (X : Fin n → α) :
    |stat n H X| ≤ |normalized H X| := by
  have hp : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hd : 0 < (n:ℝ)-1 := by linarith
  have hq : 0 < (n:ℝ) := by linarith
  rw [stat,normalized,← twice_pairSum hs,← mul_assoc,abs_mul,abs_mul,
    abs_of_pos (by positivity : 0 < ((n:ℝ)-1)⁻¹),
    abs_of_pos (by positivity : 0 < (n:ℝ)⁻¹ * 2)]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  field_simp
  linarith

omit [MeasurableSpace α] in
theorem stat_sub (H G : α × α → ℝ) (X : Fin n → α) :
    stat n (fun z => H z - G z) X = stat n H X - stat n G X := by
  simp only [stat,Sums.pairSum,← sum_edges,sum_sub_distrib,mul_sub]

theorem abs_expectation (hh : Measurable f) (hi : Integrable (fun x => f x ^ 2) μ)
    (hR : 0 < R) (ha : (∫ x, f x ^ 2 ∂μ) ≤ R^2) :
    Expected μ (fun x => |f x|) R := by
  have he := ((memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mpr hi).integrable
    (by norm_num : (1:ℝ≥0∞) ≤ 2) |>.abs
  refine ⟨he,?_⟩
  have hb : (∫ x, (2*R)*|f x| ∂μ) ≤ ∫ x, f x ^ 2 + R^2 ∂μ :=
    integral_mono (he.const_mul _) (hi.add (integrable_const _))
      (fun x => by dsimp; nlinarith only [sq_abs (f x),sq_nonneg (|f x|-R)])
  rw [integral_const_mul,integral_add hi (integrable_const _),integral_const] at hb
  simp at hb
  exact le_of_mul_le_mul_left (by nlinarith only [hb,ha] :
    (2*R)*(∫ x, |f x| ∂μ) ≤ (2*R)*R) (by positivity)

theorem stat_expectation (hc : Centered μ H) (hi : MemLp H 2 (μ.prod μ))
    (hR : 0 < R) (ha : (∫ z, H z ^ 2 ∂μ.prod μ) ≤ R^2) (hn : 2 ≤ n) :
    Expected (law μ n) (fun X => |stat n H X|) (2*R) := by
  have hp : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hd : 0 < (n:ℝ)-1 := by linarith
  obtain ⟨ht,he⟩ := hc.pair_variance hi ha n
  refine abs_expectation hc.stat_meas ?_ (by positivity) ?_ <;> simp only [stat,mul_pow]
  · exact ht.const_mul _
  rw [integral_const_mul,inv_pow,inv_mul_le_iff₀ (by positivity)]
  refine he.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [hp,sq_nonneg ((n:ℝ)-2)]) (sq_nonneg _)

theorem stat_close (hc : Centered μ H) (hi : MemLp H 2 (μ.prod μ)) (hg : Test G)
    (hs : ∀ x y, G (x,y) = G (y,x)) (h₀ : ∀ x, (∫ y, G (x,y) ∂μ) = 0)
    (hδ : 0 < δ) (he : Expected (μ.prod μ) (fun z => (H z - G z)^2) (δ^2))
    (hn : 2 ≤ n) :
    Expected (law μ n) (fun X => |stat n H X - stat n G X|) (2*δ) := by
  have hd : Centered μ (fun z => H z - G z) := by
    refine ⟨hc.measurable.sub hg.meas,fun x y => by rw [hc.symmetry x y,hs x y],?_⟩
    filter_upwards [hc.row,(hi.integrable (by norm_num)).prod_right_ae] with x hx hx'
    rw [integral_sub hx' ((row hg x).integ μ),hx,h₀ x,sub_zero]
  simp only [← stat_sub]
  exact stat_expectation hd ((memLp_two_iff_integrable_sq hd.measurable.aestronglyMeasurable).mpr
    he.integrable) hδ he.le hn

end FengWangKac.Boltzmann.Continuation.Fluctuation
