import FengWangKac.BoltzmannHSUlCover
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # Hausdorff dimension from the quantitative finite covers -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

variable {Λ : ℝ}
variable {W : ℝ → ℝ} {paths : ℕ → ℝ → Velocity → ℝ}
variable {H J : ℝ → ℝ} {d₁ d₂ P₀ : ℝ} {E : Set ℝ}
variable {t : ℝ}
variable {fees : ℕ → ℝ → ℝ} {F : Finset ℝ}
open scoped NNReal

theorem ball_ediam (x r : ℝ) :
    EMetric.diam (Metric.ball x (3*r)) ≤ ENNReal.ofReal (6*r) := by
  refine Metric.ediam_le_of_forall_dist_le ?_
  intro y hy z hz
  exact (dist_triangle_right y z x).trans (by linarith only [Metric.mem_ball.mp hy,Metric.mem_ball.mp hz])

theorem cover_price (hr : 0 < r) (hα : 0 ≤ α)
    (hh : F.card*r^α ≤ K) :
    (∑ x : F, EMetric.diam (Metric.ball (x:ℝ) (3*r)) ^ α) ≤
      ENNReal.ofReal ((6:ℝ)^α*K) := by
  refine (Finset.sum_le_sum fun (x : F) _ => ENNReal.rpow_le_rpow
    (ball_ediam (x:ℝ) r) hα).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_coe,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hα,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),Real.mul_rpow (by norm_num) hr.le,
    mul_left_comm]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hh (by positivity))

theorem cover_dimension (hα : 0 ≤ α) (hR : 0 < R)
    (h : ∀ r ∈ Ioc (0:ℝ) R, ∃ F : Finset ℝ, F.card*r^α ≤ K ∧
      E ⊆ ⋃ x : F, Metric.ball (x:ℝ) (3*r)) :
    dimH E ≤ ENNReal.ofReal α := by
  choose F hs he using fun n => h _ (stepSize_range hR n)
  let r := stepSize R
  let U := fun (n : ℕ) (x : F n) => Metric.ball (x:ℝ) (3*r n)
  have ht : Tendsto (fun n => ENNReal.ofReal (6*r n)) atTop (𝓝 0) := by
    simpa only [mul_zero,ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal ((stepSize_limit R).const_mul 6)
  have hm := Measure.hausdorffMeasure_le_liminf_sum α E _ ht U
    (Eventually.of_forall fun n x => ball_ediam x (r n)) (Eventually.of_forall he)
  have hx := hm.trans (liminf_le_of_frequently_le (Eventually.frequently
    (Eventually.of_forall fun n => cover_price (stepSize_range hR n).1 hα (hs n))))
  rw [ENNReal.ofReal,Real.toNNReal_of_nonneg hα]
  exact dimH_le_of_hausdorffMeasure_ne_top (d := ⟨α,hα⟩)
    ((hx.trans_lt ENNReal.ofReal_lt_top).ne)

theorem local_dimension (hp : 0 < p) (hα : 0 ≤ α) (hR : 0 < R)
    (hc : ∀ n, Charge (paths n) (fees n) α p K R B)
    (hδ : 0 < δ) (hT : 0 ≤ T) :
    dimH {x ∈ Icc δ T | Burst paths x} ≤ ENNReal.ofReal α := by
  refine cover_dimension (K := 2*K*(T+1+B)) hα
    (lt_min hR (lt_min (half_pos hδ) one_pos)) ?_
  intro r hr
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp (le_min_iff.mp hr.2).2
  refine burst_cover hp hc ⟨hr.1,hr.2.trans (min_le_left _ _)⟩
    (by positivity : 0 ≤ T+1) ?_ (fun _ hx => hx.2)
  intro x hx
  exact ⟨by linarith only [hx.1.1,h₁],by linarith only [hx.1.2,h₂]⟩

theorem burst_dimension (hp : 0 < p) (hα : 0 ≤ α) (hR : 0 < R)
    (hc : ∀ n, Charge (paths n) (fees n) α p K R B) :
    dimH {t | 0 < t ∧ Burst paths t} ≤ ENNReal.ofReal α := by
  let E (n : ℕ) := {t ∈ Icc (1/((n:ℝ)+1)) ((n:ℝ)+1) | Burst paths t}
  have hsub : {t | 0 < t ∧ Burst paths t} ⊆ ⋃ n, E n := by
    intro t ht
    have ht' : 0 < t := ht.1
    obtain ⟨n,hn⟩ := exists_nat_gt (max (1/t) t)
    obtain ⟨hi,hj⟩ := max_lt_iff.mp hn
    refine mem_iUnion.mpr ⟨n,⟨?_,hj.le.trans (le_add_of_nonneg_right one_pos.le)⟩,ht.2⟩
    rw [div_le_iff₀ (by positivity)]
    linarith only [ht',(div_lt_iff₀ ht').mp hi]
  refine (dimH_mono hsub).trans ?_
  rw [dimH_iUnion]
  exact iSup_le fun n => local_dimension hp hα hR hc (by positivity) (by positivity)

end FengWangKac.Boltzmann.Continuation.Partial
