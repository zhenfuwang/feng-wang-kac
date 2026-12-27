import FengWangKac.BoltzmannDecayBarrier

/-! # Propagation of a Gaussian lower bound by strict comparison -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


namespace Decay
open Sums
open scoped ContDiff
variable {b : Angular} {β : ℝ → ℝ} {γ C D A B K L M R r t s a c T θ l ν : ℝ}
variable {i j k m n : ℕ} {f g h u₀ : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {v w x y z δ η ξ ζ : Velocity} {p q : Pair} {σ : Direction} {W : Rate}
variable {F G H : Pair → ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X Y : Spin} {R₀ D₀ M₀ L₀ K₀ A₀ C₀ : ℝ} {ρ : Measure ℝ}

theorem gaussian_derivative (v : Velocity) (c D A t : ℝ) :
    HasDerivAt (fun r => bell (amplitude c D r) A v)
      (-D*bell (amplitude c D t) A v) t := by
  unfold bell amplitude
  convert ((((hasDerivAt_id' t).const_mul (-D)).exp.const_mul c).mul_const
    (exp (-A * ‖v‖ ^ 2))) using 1
  ring

theorem ClassicalFlow.comparison (h : ClassicalFlow b γ u T L)
    (hb : b.Folded) (hγ : VerySoft γ) (hf : PositiveDensity (u 0))
    (hc : 0 < c) (ha : 0 < A) (hi : ∀ v, bell c A v ≤ u 0 v)
    (hd : loss b γ L A < D) (hs : s ∈ Icc (0:ℝ) T) (v : Velocity) :
    bell (amplitude c D s) A v ≤ u s v := by
  have hp := (loss_nonneg b γ h.initial.nonneg ha.le).trans hd.le
  by_contra! hv
  have hm : difference u c A D (s,v) < 0 := sub_neg.mpr hv
  obtain ⟨t,ht,w,hw,hmin⟩ := attained (difference_continuous h hb hγ c A D)
    ha (fun _ ht => difference_lower h hc.le hp ht) hs hm
  have ht' : 0 < t := by
    rcases ht.1.eq_or_lt with he|he
    · subst t
      simp only [difference,amplitude,mul_zero,exp_zero,mul_one] at hw
      linarith only [hw,hi w]
    exact he
  have ht₀ := amplitude_pos hc D t
  have hh : Contact (u t) (amplitude c D t) A w := hmin t ht
  have hl := hh.collision_lower ht₀.le ha.le (h.background hb hγ hf ht)
    (h.second ht) (by decide) hb hγ
  have he := derivative_at_minimum (P := fun r => difference u c A D (r,w)) ht' ht.2
    ((h.equation t ht w).sub (gaussian_derivative w c D A t).hasDerivWithinAt)
    (fun r hr => hmin r hr w)
  have hu : 0 < bell (amplitude c D t) A w := mul_pos ht₀ (exp_pos _)
  linarith only [he,hl,mul_lt_mul_of_pos_right hd hu]

theorem ClassicalFlow.lower (h : ClassicalFlow b γ u T L)
    (hb : b.Folded) (hγ : VerySoft γ) (hf : PositiveDensity (u 0))
    (hc : 0 < c) (ha : 0 < A) (hi : ∀ v, bell c A v ≤ u 0 v)
    (ht : t ∈ Icc (0:ℝ) T) (v : Velocity) :
    bell (amplitude c (loss b γ L A+1) T) A v ≤ u t v := by
  have hd := add_nonneg (loss_nonneg b γ h.initial.nonneg ha.le) zero_le_one
  exact (mul_le_mul_of_nonneg_right (amplitude_mono hc.le hd ht.2) (exp_pos _).le).trans
    (h.comparison hb hγ hf hc ha hi (lt_add_one _) ht v)

end Decay

end FengWangKac.Boltzmann
