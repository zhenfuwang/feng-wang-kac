import FengWangKac.KacLinearDrift

/-! # Squared noise integrability for unbounded linear tests -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff Topology ENNReal

namespace FengWangKac.KacProcess
open ParticleFisher

variable {N : ℕ} {a : InitialBounds} {W R : RadialWeight N}
variable {f g φ : Configuration N → ℝ} {F G : ℝ → Configuration N → ℝ}
variable {μ ν : Measure (Configuration N)} {t s r c B : ℝ} {A D : Set (Configuration N)}
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {X Y : ℝ → Ω → Configuration N}
variable {hn : 0 < N} {H : Ω → ℝ} {U : Set Ω}
open KacDiffusion Finset Metric Sharp.Difference
variable {z : Velocity} {V : Configuration N} {δ C K D : ℝ}
  {i j : Fin N} {k : Fin 3} {S : Set (Configuration N)}

variable (L : Configuration N →L[ℝ] ℝ)

theorem column_component (hn : 0 < N) (V : Configuration N) (i j : Fin N) (k : Fin 3) :
    ‖L (column V i j k)‖^2 ≤ ‖L‖^2 * (16 * cost (V i - V j)) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm (column V i j k)) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left
    ((Finset.single_le_sum (f := fun l => ‖column V i j l‖^2)
      (fun l _ => sq_nonneg _) (mem_univ k)).trans (pair_quadratic hn V i j)) (sq_nonneg _)

theorem PairCost.column (hc : PairCost W) (hn : 0 < N) (hne : i ≠ j) (k : Fin 3) :
    Integrable (fun V => L (KacDiffusion.column V i j k) * L (KacDiffusion.column V i j k))
      W.law := by
  have hm := L.continuous.measurable.comp (column_measurable i j k)
  refine (((hc hne).const_mul 16).const_mul (‖L‖^2)).mono' (hm.mul hm).aestronglyMeasurable ?_
  filter_upwards with V
  rw [norm_mul,← sq]
  exact column_component L hn V i j k

theorem PairCost.noise (hc : PairCost W) (hn : 0 < N) :
    Integrable (fun V => ‖noiseGradient L V‖^2) W.law := by
  simp only [noiseGradient_sq,covariation,L.fderiv]
  exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j hj =>
    integrable_finset_sum _ fun k _ => hc.column L hn (Finset.mem_Ioi.mp hj).ne k

end FengWangKac.KacProcess
