import FengWangKac.KacProcessProbe

/-! # Recovering configuration distance from compact observations -/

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

theorem probe_dist {m : ℕ} {P : Configuration N}
    (hv : ‖energy V‖ ≤ m) (hp : ‖energy P‖ ≤ m) (hd : 0 ≤ δ)
    (h : ∀ i k, dist (probe m i k V) (probe m i k P) ≤ δ) : dist V P ≤ δ := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg hd).mpr
  intro i
  apply le_of_sq_le_sq _ hd
  rw [EuclideanSpace.norm_sq_eq]
  have he (k : Fin 3) : ‖(V-P) i k‖^2 ≤ (δ/3)^2 := by
    have hk := h i k
    rw [probe_inside hv,probe_inside hp,Real.dist_eq,← mul_sub,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 3)] at hk
    apply pow_le_pow_left₀ (norm_nonneg _)
    change ‖V i k - P i k‖ ≤ δ/3
    rw [Real.norm_eq_abs]
    linarith only [hk]
  refine (Finset.sum_le_sum (fun k _ => he k)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  nlinarith [sq_nonneg δ]

end FengWangKac.KacProcess
