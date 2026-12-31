import FengWangKac.BoltzmannHSEoScheme
import FengWangKac.BoltzmannHSUjInverse

/-! # A uniform Gaussian floor independent of the peak height -/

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

open Appendix.Regularized Decay
variable {c₀ A₀ Λ : ℝ}
theorem contact_lower (hf : LogSlice f c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hB : Expected volume (fun y => f y^3) B)
    (hc : 0 < c₀) (ha : 0 < A₀) (h : Contact f c₀ A₀ v) (hv : f v ≤ bell c₀ A₀ v) :
    -(Spread.basePrice b B*(1+A₀))*bell c₀ A₀ v ≤ softQ b γ f v := by
  have hp : 0 < bell c₀ A₀ v := mul_pos hc (exp_pos _)
  have ht : Spread.Touch f v ((1+A₀)*bell c₀ A₀ v) := by
    refine ⟨hv.trans (le_mul_of_one_le_left hp.le (by linarith)),fun z => ?_⟩
    linarith only [h.average hc.le z,mul_nonneg hp.le (sq_nonneg ‖z‖)]
  have hg : Spread.Gain γ f v ((1+A₀)*bell c₀ A₀ v) (1/4) 0 :=
    fun s _ => integral_nonneg (Spread.retained_nonneg (Spread.background hf) v _ s)
  linarith only [ht.collision hf hb hγ hB (by norm_num) le_rfl le_rfl hg]

theorem compare_floor (h : LogSolution b γ u T c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hB : ∀ t ∈ Icc (0:ℝ) T, Expected volume (fun y => u t y^3) B)
    (hc : 0 < c₀) (ha : 0 < A₀) (hi : ∀ v, bell c₀ A₀ v ≤ u 0 v)
    (hd : Spread.basePrice b B*(1+A₀) < d)
    (ht : t ∈ Icc (0:ℝ) T) (v : Velocity) : bell (Decay.amplitude c₀ d t) A₀ v ≤ u t v := by
  have h₀ := left_mem_Icc.mpr h.time
  have hB' := Spread.cubic_nonneg (Spread.background h.initial) (hB 0 h₀)
  have hp := (mul_nonneg (Spread.basePrice_nonneg b hB') (show 0 ≤ 1+A₀ by positivity)).trans hd.le
  have hj : ContinuousOn (Decay.difference u c₀ A₀ d) (Icc 0 T ×ˢ (univ : Set Velocity)) :=
    (joint h).sub (show Continuous (fun z : ℝ × Velocity =>
      bell (Decay.amplitude c₀ d z.1) A₀ z.2) by unfold bell Decay.amplitude; fun_prop).continuousOn
  have hl (r) (hr : r ∈ Icc (0:ℝ) T) (w : Velocity) :
      -bell c₀ A₀ w ≤ Decay.difference u c₀ A₀ d (r,w) := by
    have he := amplitude_mono hc.le hp hr.1
    simp only [Decay.amplitude,mul_zero,exp_zero,mul_one] at he
    have hh : bell (Decay.amplitude c₀ d r) A₀ w ≤ bell c₀ A₀ w :=
      mul_le_mul_of_nonneg_right he (exp_pos _).le
    change -bell c₀ A₀ w ≤ u r w - bell (Decay.amplitude c₀ d r) A₀ w
    linarith only [hh,(h.slice _ hr).density.pos w]
  by_contra! hv
  obtain ⟨r,hr,w,hw,hmin⟩ := attained hj ha hl ht
    (show Decay.difference u c₀ A₀ d (t,v) < 0 from sub_neg.mpr hv)
  have hr' : 0 < r := by
    rcases hr.1.eq_or_lt with he|he
    · subst r
      simp only [Decay.difference,Decay.amplitude,mul_zero,exp_zero,mul_one] at hw
      linarith only [hw,hi w]
    exact he
  have htr := amplitude_pos hc d r
  have hh : Contact (u r) (Decay.amplitude c₀ d r) A₀ w := hmin r hr
  have hq := contact_lower (h.slice r hr) hb hγ (hB r hr) htr ha hh (sub_neg.mp hw).le
  have he := derivative_at_minimum (P := fun y => Decay.difference u c₀ A₀ d (y,w)) hr' hr.2
    ((time_within h hb.folded hγ hr w).sub (gaussian_derivative w c₀ d A₀ r).hasDerivWithinAt)
    (fun y hy => hmin y hy w)
  have hu : 0 < bell (Decay.amplitude c₀ d r) A₀ w := mul_pos htr (exp_pos _)
  linarith only [he,hq,mul_lt_mul_of_pos_right hd hu]


end FengWangKac.Boltzmann.Continuation.Partial
