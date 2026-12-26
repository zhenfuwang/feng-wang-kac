import FengWangKac.FisherCylinder
import FengWangKac.InitialBarrierAffine

/-!
# A delayed cylinder bound independent of the initial gradient

Multiply the upper Bernstein quantity by one minus the decaying
exponential. This kills its initial value. The derivative of the
multiplier costs at most another copy of the dissipated quantity.
-/

noncomputable section
open Real Set Metric
open scoped ContDiff

namespace FengWangKac.FisherCeiling

def ramp (t : ℝ) := 1 - exp (-t)

theorem ramp_range {t : ℝ} (ht : 0 ≤ t) : ramp t ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ht)),
    sub_le_self _ (exp_pos _).le⟩

theorem ramp_pos {t : ℝ} (ht : 0 < t) : 0 < ramp t :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos ht))

theorem ramp_mono : Monotone ramp :=
  fun _ _ h => sub_le_sub_left (exp_le_exp.mpr (neg_le_neg h)) _

theorem ramp_deriv (t : ℝ) : HasDerivAt ramp (exp (-t)) t := by
  simpa only [ramp,Pi.neg_def, mul_neg, mul_one, neg_neg] using
    ((hasDerivAt_id' t).neg.exp.const_sub 1)

theorem ramp_operator {Z : ℝ → Velocity → ℝ} {t : ℝ} {x : Velocity}
    (hs : ContDiff ℝ (1+1) (Z t)) (hd : DifferentiableAt ℝ (fun s => Z s x) t)
    (S : DiffusionFrame) :
    scoreOperator S 0 (fun s v => ramp s * Z s v) t x =
      exp (-t) * Z t x + ramp t * scoreOperator S 0 Z t x := by
  have he := ((ramp_deriv t).mul hd.hasDerivAt).deriv
  simp only [Pi.mul_def] at he
  simp only [scoreOperator,he,InitialBarrier.lap_scale hs,frameBilinear,inner_zero_left,
    zero_mul,Finset.sum_const_zero,mul_zero,sub_zero]
  ring

theorem delayed_bound {Z V W : ℝ → Velocity → ℝ} {T K R B c : ℝ}
    (σ : ℝ → Velocity → DiffusionFrame)
    (hT : 0 ≤ T) (hK : 1 ≤ K) (hB : 0 < B) (hc : 0 < c)
    (hz : ContinuousOn (Function.uncurry Z) (Ici 0 ×ˢ univ))
    (hv : ContinuousOn (Function.uncurry V) (Ici 0 ×ˢ univ))
    (hspace : ∀ t, 0 < t → ContDiff ℝ (1+1) (Z t) ∧ ContDiff ℝ (1+1) (V t))
    (htime : ∀ t, 0 < t → ∀ v, DifferentiableAt ℝ (fun s => Z s v) t ∧
      DifferentiableAt ℝ (fun s => V s v) t)
    (hsupp : ∀ t ∈ Icc 0 T, ∀ v, R ≤ ‖v‖ → Z t v = 0)
    (hw : ∀ t ∈ Ioc 0 T, ∀ v, 0 ≤ W t v)
    (hb : ∀ t ∈ Icc 0 T, ∀ v ∈ closedBall (0 : Velocity) R, V t v ∈ Icc 0 (K^2))
    (hle : ∀ t ∈ Ioc 0 T, ∀ v, Z t v ≤ W t v)
    (htop : ∀ t ∈ Ioc 0 T, ∀ v ∈ closedBall (0 : Velocity) R, 0 < Z t v →
      scoreOperator (σ t v) 0 Z t v ≤ B * K * W t v)
    (hlow : ∀ t ∈ Ioc 0 T, ∀ v ∈ closedBall (0 : Velocity) R,
      scoreOperator (σ t v) 0 V t v ≤ -(2*c) * W t v + 16 * π * K ^ 3)
    (v : Velocity) (hvR : ‖v‖ ≤ R) :
    ramp T * Z T v ≤ (max 0 ((B+1+1)/(2*c) * (16*π)) + (B+1+1)/(2*c)) * K ^ 3 := by
  have hr : Continuous ramp := continuous_iff_continuousAt.mpr fun s => (ramp_deriv s).continuousAt
  refine cylinder_bound (Z := fun s x => ramp s * Z s x) (V := V) (W := W)
    (R := R) (I := 0) (B := B+1) σ hT (zero_lt_one.trans_le hK) (by positivity) hc le_rfl
    ((hr.comp continuous_fst).continuousOn.mul hz) hv ?_ ?_ ?_ ?_ hb ?_ ?_ hlow v hvR
  · intro t ht
    exact ⟨contDiff_const.mul (hspace t ht).1,(hspace t ht).2⟩
  · intro t ht x
    exact ⟨(ramp_deriv t).differentiableAt.mul (htime t ht x).1,(htime t ht x).2⟩
  · intro t ht x hx
    simp only [hsupp t ht x hx,mul_zero]
  · intro x _
    simp [ramp]
  · intro t ht x
    exact (mul_le_mul_of_nonneg_left (hle t ht x) (ramp_range ht.1.le).1).trans
      (mul_le_of_le_one_left (hw t ht x) (ramp_range ht.1.le).2)
  · intro t ht x hx hz'
    rw [ramp_operator (hspace t ht.1).1 (htime t ht.1 x).1]
    have hr' := ramp_range ht.1.le
    have hz₀ := pos_of_mul_pos_right hz' hr'.1
    have ht₁ := htop t ht x hx hz₀
    have hw₁ := hw t ht x
    have h₁ := (mul_le_mul_of_nonneg_left (hle t ht x) (exp_pos (-t)).le).trans
      (mul_le_mul_of_nonneg_right ((exp_le_one_iff.mpr (neg_nonpos.mpr ht.1.le)).trans hK) hw₁)
    have hk := zero_lt_one.trans_le hK
    have h₂ := (mul_le_mul_of_nonneg_left ht₁ hr'.1).trans
      (mul_le_of_le_one_left (by positivity) hr'.2)
    linarith only [h₁,h₂]

end FengWangKac.FisherCeiling
