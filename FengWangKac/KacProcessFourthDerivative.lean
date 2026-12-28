import FengWangKac.KacProcessMeanSquare

/-! # From mean-square increments to the mean fourth moment derivative -/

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

theorem Realization.fourth_derivative (h : Realization (propagator W hn) μ Q X)
    (hs : 0 ≤ s) (hst : s ≤ t) (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (ha : MomentControl W φ C g) (hd : 0 < δ) (he : δ ≤ 1) :
    (∫ x, fourthRate φ (φ (X s x)) (X t x) ∂Q) ≤
      C * (δ⁻¹)^3 * ((t-s) * budget W g) + δ * budget W g := by
  have hp := hs.trans hst
  have hi := (h.fourth_balance hs hst hc hk).rate t (Set.right_mem_Icc.mpr hst)
  have hj := (h.square_balance hs hst hc hk).final.const_mul (C * (δ⁻¹)^3)
  have hl := (h.comp_int hp ha.integrable).const_mul δ
  refine (integral_mono hi (hj.add hl) (fun _ => ha.fourth δ hd he _ _)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hj hl,integral_const_mul,integral_const_mul]
  have := ha.nonneg
  exact add_le_add (mul_le_mul_of_nonneg_left (h.mean_square hs hst hc hk ha) (by positivity))
    (mul_le_mul_of_nonneg_left (h.mean_le hp ha.integrable) hd.le)

end FengWangKac.KacProcess
