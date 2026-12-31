import FengWangKac.BoltzmannSampleSwaps
import FengWangKac.BoltzmannDoubleStat
import FengWangKac.BoltzmannAverageIntegral

/-! # Integrating the sign estimate without a bound on the original kernel -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped ENNReal Topology InnerProductSpace symmDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Restart.Sample
open Sums Sharp Sharp.Rosenthal Sharp.Ghost

variable {α : Type*} {n N k : ℕ} {H G : α × α → ℝ} {f : α → ℝ}
variable {i j : Fin n} {A B C K d r t s v w x y z a b : ℝ}

variable [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]


theorem residual_mean (he : Expected (law μ n) (overflow H) A) :
    Expected (doubleLaw μ n) (residual H) A := by
  let F := fun (m : Mask n) (Z : Copies n α) => overflow H (mix m Z.1 Z.2)
  have hi (m : Mask n) : Integrable (F m) (doubleLaw μ n) :=
    (mix_law m).integrable_comp_of_integrable he.integrable
  obtain ⟨hi',ht⟩ := integral_avg (F := F) hi
  refine ⟨hi',ht.trans_le (avg_le fun m => ?_)⟩
  exact (pull_integral (mix_law m) he.integrable).trans_le he.le

theorem double_tail (hc : Centered μ H) (hn : 2 ≤ n) (hs : 0 ≤ s)
    (he : Expected (law μ n) (overflow H) A) :
    Expected (doubleLaw μ n)
      (fun Z => max (|doubleStat n H Z| - 512*s) 0) (signCost s + 16*A) := by
  have h := residual_mean he
  have hm := ((hc.doubleStat_meas (n := n) (N := n)).abs.sub_const (512*s)).sup
    (measurable_const (a := (0:ℝ)))
  have hi := (integrable_const (μ := doubleLaw μ n) (signCost s)).add
    (h.integrable.const_mul 16)
  obtain ⟨hv,hv'⟩ := exchange_majorant hm (fun _ => le_max_right _ _) hi
    (fun Z => swaps hc.symmetry hn Z hs)
  refine ⟨hv,hv'.trans ?_⟩
  rw [integral_add' (integrable_const _) (h.integrable.const_mul 16),
    integral_const_mul,integral_const]
  simpa using add_le_add (le_refl (signCost s)) (mul_le_mul_of_nonneg_left h.le (by norm_num : (0:ℝ) ≤ 16))

theorem statistic_tail (hc : Centered μ H) (hi : Integrable H (μ.prod μ))
    (hn : 2 ≤ n) (hs : 0 ≤ s) (he : Expected (law μ n) (overflow H) A) :
    Expected (law μ n) (fun V => max (|stat n H V| - 512*s) 0) (signCost s + 16*A) := by
  have hd := double_tail hc hn hs he
  have hv : ∀ᵐ X ∂law μ n, max (|stat n H X| - 512*s) 0 ≤
      ∫ Y, max (|doubleStat n H (X,Y)| - 512*s) 0 ∂law μ n := by
    filter_upwards [hc.double_mean hi n n,hd.integrable.prod_right_ae] with X hx hy
    rw [← hx.2]
    refine max_le ?_ (integral_nonneg (fun _ => le_max_right _ _))
    refine (sub_le_sub abs_integral_le_integral_abs le_rfl).trans ?_
    · have hh := hx.1.abs.sub (integrable_const (μ := law μ n) (512*s))
      refine le_trans (le_of_eq ?_) (integral_mono hh hy (fun _ => le_max_left _ _))
      rw [integral_sub' hx.1.abs (integrable_const _),integral_const]
      simp
  have hm := ((hc.stat_meas (n := n) (N := n)).abs.sub_const (512*s)).sup
    (measurable_const (a := (0:ℝ)))
  have ht := hd.integrable.integral_prod_left.mono' hm.aestronglyMeasurable
    (hv.mono fun X h => (Real.norm_of_nonneg (le_max_right _ _)).le.trans h)
  exact ⟨ht,(integral_mono_ae ht hd.integrable.integral_prod_left hv).trans
    ((integral_prod _ hd.integrable).symm.trans_le hd.le)⟩

end Continuation.Fluctuation.Restart.Sample
end FengWangKac.Boltzmann
