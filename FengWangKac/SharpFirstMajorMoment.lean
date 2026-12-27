import FengWangKac.SharpFirstFourth
import FengWangKac.SharpFirstPairMoment
import FengWangKac.SharpFirstRealization

/-! # Uniform velocity and particle moments for the entropy cutoffs -/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff
namespace FengWangKac.Sharp.First

variable {n : ℕ} {hn : 1 ≤ n} {l L G H p M T h B C D : ℝ}

section Fixed
variable {g f : Velocity → ℝ}

structure MajorMoment (B : ℝ) (g f : Velocity → ℝ) (D : ℝ) : Prop where
  meas : Measurable (major B g f)
  int : Integrable (fun v => major B g f v * (g v + f v))
  bound : (∫ v, major B g f v * (g v + f v)) ≤ D

theorem major_moment (B : ℝ) (hs : ContDiff ℝ ∞ g) (ht : ContDiff ℝ ∞ f)
    (hg : ∀ v, 0 ≤ g v) (hf : ∀ v, 0 < f v)
    (hx : Fourth (g+f) (fun v => ‖phi g f v‖) C)
    (hy : Fourth (g+f) (psi g f) D) :
    MajorMoment B g f (8 * (C + B^4 * D)) := by
  refine ⟨major_measurable B hs ht hg hf,?_,?_⟩
  · simp only [major,mul_assoc,add_mul]
    exact (hx.1.add'' (hy.1.const_mul _)).const_mul _
  · change (∫ v, major B g f v * (g+f) v) ≤ _
    simp only [major,mul_assoc,add_mul]
    rw [integral_const_mul,integral_add hx.1 (hy.1.const_mul _),integral_const_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add hx.2
      (mul_le_mul_of_nonneg_left hy.2 (by positivity))) (by norm_num)

theorem MajorMoment.left (w : MajorMoment B g f D) (hs : Continuous g)
    (hg : ∀ v, 0 ≤ g v) (hf : ∀ v, 0 < f v) :
    Integrable (fun v => major B g f v * g v) ∧ (∫ v, major B g f v * g v) ≤ D := by
  have hb (v) := mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (a := g v) (hf v).le) (major_nonneg B g f v)
  have hi : Integrable (fun v => major B g f v * g v) := by
    refine w.int.mono' (w.meas.mul hs.measurable).aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (mul_nonneg (major_nonneg _ _ _ _) (hg v))]
    exact hb v
  exact ⟨hi,(integral_mono hi w.int hb).trans w.bound⟩

end Fixed

variable {P : ℝ → Configuration n → ℝ} {A : ℝ → Configuration n → Configuration n}
  {g u : ℝ → Velocity → ℝ}

theorem Evolution.major_moments
    (e : Evolution hn P A g (fun t => smooth h (u t)) (refFlux h u) T)
    (d : Reference l L G H u) (hp : 1 < p) (hM : 0 < M) (ha : AllPowers u T p M)
    (hh : 0 < h) (hh' : h ≤ 1) (hr : (n:ℝ) * h^2 ≤ 1)
    (hw : GlobalPowerEstimate P (fun t => tensorDensity (smooth h (u t)))
      (fun t => shiftScore (smooth h (u t)) (A t)) T p M) (B : ℝ) :
    ∃ D : ℝ, ∀ t ∈ Icc 0 T, MajorMoment B (g t) (smooth h (u t)) D := by
  obtain ⟨C,hC⟩ := phi_fourth d hp hM ha hn hh hh' hr e.scores.weak e.initial e.regular
    (fun t ht => (e.data t ht).2.1)
  refine ⟨8 * (C + B^4 * logFourth p M),fun t ht => ?_⟩
  have hs := e.regular.smooth t ht.1
  have ht' := smooth_contDiff (d.diff t ht.1).continuous hh
  have hg := (e.data t ht.1).2.1
  have hf := e.positive t ht.1
  have hm := hw.moments t ht
  obtain ⟨hi,hb⟩ := oneVelocity_power hn (e.transfer t ht.1).pair hf hp.le hm.1 hm.2
  have he : (fun v => smooth h (u t) v * (oneVelocity hn (P t) v / smooth h (u t) v)^p) =ᵐ[volume]
      (fun v => smooth h (u t) v * (g t v / smooth h (u t) v)^p) := by
    filter_upwards [e.regular.repr t ht.1] with v hv
    rw [hv]
  exact major_moment B hs ht' hg hf.pos (hC t ht) (psi_fourth hp hg hf
    (psi_smooth hs ht' hg hf.pos).continuous (hs.continuous.add ht'.continuous)
    (hi.congr he) ((integral_congr_ae he).symm.trans_le hb))

end FengWangKac.Sharp.First
