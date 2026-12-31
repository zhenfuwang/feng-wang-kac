import FengWangKac.BoltzmannGrowingEnergy

/-! # An overflow estimate for centered kernels with a growing pointwise bound -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped ENNReal Topology InnerProductSpace symmDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Restart.Growing
open Sums Sharp Sharp.Rosenthal Sharp.Ghost Sample

variable {α : Type*} {n N k : ℕ} {H G : α × α → ℝ} {f : α → ℝ}
variable {i j : Fin n} {A B C K d r t s v w x y z a b : ℝ}

variable [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

theorem UnitPair.sum (h : UnitPair H) (μ : Measure α) [IsProbabilityMeasure μ]
    (hn : 2 ≤ n) (X : Fin n → α) :
    Sums.pairSum H X ≤
      n * (|stat n (Rosenthal.center μ H) X| + ∑ i, Rosenthal.rowMean μ H (X i)) := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)-1 := by linarith
  have hm : 0 ≤ ∫ p, H p ∂μ.prod μ := integral_nonneg fun _ => (h.range _).1
  have ht (i j : Fin n) (_ : i < j) : H (X i,X j) ≤
      Rosenthal.center μ H (X i,X j) +
        (Rosenthal.rowMean μ H (X i) + Rosenthal.rowMean μ H (X j)) := by
    unfold Rosenthal.center
    dsimp
    linarith only [hm]
  refine (pairs_mono ht).trans ?_
  rw [Sums.pairs_add,pair_projection]
  change Sums.pairSum (Rosenthal.center μ H) X + _ ≤ _
  have he : ((n:ℝ)-1)*stat n (Rosenthal.center μ H) X =
      Sums.pairSum (Rosenthal.center μ H) X := mul_inv_cancel_left₀ hp.ne' _
  rw [← he,← mul_add]
  have hd : 0 ≤ ∑ i, Rosenthal.rowMean μ H (X i) :=
    sum_nonneg fun i _ => (h.drift μ _).1
  exact (mul_le_mul_of_nonneg_left (add_le_add (le_abs_self _) le_rfl) hp.le).trans
    (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity))

def expense (n : ℕ) (B : ℝ) :=
  B * n * (centeredCost (n * B⁻¹) + exp (-5 * (n * B⁻¹)))

omit [MeasurableSpace α] in
theorem overflow_from_sum (hB : 0 < B) (n : ℕ)
    (he : x ≤ B * (n * (z+w))) :
    max (x - 32*(n:ℝ)^2) 0 ≤ (B*n) *
      (max (z-8*(n*B⁻¹)) 0 + max (w-8*(n*B⁻¹)) 0) := by
  have hp : 0 ≤ B * n := by positivity
  refine max_le ?_ (mul_nonneg hp (add_nonneg (le_max_right _ _) (le_max_right _ _)))
  have h := mul_le_mul_of_nonneg_left (add_le_add (le_max_left (z-8*(n*B⁻¹)) 0)
    (le_max_left (w-8*(n*B⁻¹)) 0)) hp
  have hs : B*(n:ℝ)*(n*B⁻¹) = n^2 := by field_simp
  linarith only [h,he,hs,sq_nonneg (n:ℝ)]

theorem overflow_bound (hc : Centered μ H) (hn : 2 ≤ n) (hb : 0 < B)
    (hh : Expected (μ.prod μ) (fun z => H z ^ 2) 1)
    (hu : ∀ z, H z ^ 2 ≤ B) :
    Expected (law μ n) (overflow H) (expense n B) := by
  let G := fun z => B⁻¹ * H z ^ 2
  have hg : UnitPair G := by
    refine ⟨measurable_const.mul (hc.measurable.pow_const _),
      fun x y => by simp only [G,hc.symmetry x y],fun p =>
        ⟨mul_nonneg (by positivity) (sq_nonneg _),?_⟩⟩
    exact (inv_mul_le_iff₀ hb).mpr (by simpa using hu p)
  have he : Expected (μ.prod μ) G B⁻¹ := by
    simpa only [G,mul_one] using hh.scale (inv_nonneg.mpr hb.le)
  have h := (hg.fluctuation μ hn (n*B⁻¹)).add (hg.projected he n)
  refine (h.scale (by positivity : 0 ≤ B*n)).mono (overflow_meas hc)
    (fun _ => le_max_right _ _) (fun X => overflow_from_sum hb n ?_)
  have hs : squares H X = B * Sums.pairSum G X := by
    unfold squares Sums.pairSum G
    simp only [pairs_mul,mul_inv_cancel_left₀ hb.ne']
  rw [hs]
  exact mul_le_mul_of_nonneg_left (hg.sum μ hn X) hb.le

theorem bound (hc : Centered μ H) (hn : 2 ≤ n) (hb : 0 < B)
    (hh : Expected (μ.prod μ) (fun z => H z ^ 2) 1)
    (hu : ∀ z, H z ^ 2 ≤ B) (hs : 0 ≤ s) :
    Expected (law μ n) (fun V => max (|stat n H V| - 512*s) 0)
      (signCost s + 16 * expense n B) := by
  have hi : MemLp H 2 (μ.prod μ) :=
    (memLp_two_iff_integrable_sq hc.measurable.aestronglyMeasurable).mpr hh.integrable
  exact statistic_tail hc (hi.integrable (by norm_num)) hn hs (overflow_bound hc hn hb hh hu)

end Continuation.Fluctuation.Restart.Growing
end FengWangKac.Boltzmann
