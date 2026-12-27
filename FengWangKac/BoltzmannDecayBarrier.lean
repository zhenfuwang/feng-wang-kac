import FengWangKac.BoltzmannDecayMinimum

/-! # A negative minimum of the difference from a Gaussian is attained -/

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

theorem attained {P : ℝ × Velocity → ℝ}
    (hc : ContinuousOn P (Icc 0 T ×ˢ (univ : Set Velocity)))
    (ha : 0 < A) (hl : ∀ t ∈ Icc (0:ℝ) T, ∀ v, -bell c A v ≤ P (t,v))
    (hs : s ∈ Icc (0:ℝ) T) (hv : P (s,v) < 0) :
    ∃ t ∈ Icc (0:ℝ) T, ∃ w, P (t,w) < 0 ∧
      ∀ r ∈ Icc (0:ℝ) T, ∀ y, P (t,w) ≤ P (r,y) := by
  obtain ⟨R,hR⟩ := gaussian_far c ha (neg_pos.mpr hv)
  let K := Metric.closedBall (0:Velocity) (max R ‖v‖)
  have hm : v ∈ K := by simp [K,Metric.mem_closedBall]
  have ht : IsCompact K := isCompact_closedBall _ _
  have hi : Icc 0 T ×ˢ K ⊆ Icc 0 T ×ˢ (univ : Set Velocity) :=
    fun _ hz => ⟨hz.1,mem_univ _⟩
  obtain ⟨⟨t,w⟩,⟨ht',_⟩,hmin⟩ := (isCompact_Icc.prod ht).exists_isMinOn
    ⟨(s,v),hs,hm⟩ (hc.mono hi)
  have he : P (t,w) ≤ P (s,v) := hmin ⟨hs,hm⟩
  refine ⟨t,ht',w,he.trans_lt hv,?_⟩
  intro r hr y
  by_cases hy : y ∈ K
  · exact hmin ⟨hr,hy⟩
  rw [show K = Metric.closedBall (0:Velocity) (max R ‖v‖) from rfl,
    Metric.mem_closedBall,dist_zero_right,not_le] at hy
  have hh := hR y ((le_max_left _ _).trans hy.le)
  exact he.trans ((show P (s,v) ≤ -bell c A y by linarith only [hh]).trans (hl r hr y))

def amplitude (c D t : ℝ) := c * exp (-D*t)

def difference (u : ℝ → Velocity → ℝ) (c A D : ℝ) (z : ℝ × Velocity) :=
  u z.1 z.2 - bell (amplitude c D z.1) A z.2

theorem amplitude_pos (hc : 0 < c) (D t : ℝ) : 0 < amplitude c D t :=
  mul_pos hc (exp_pos _)

theorem amplitude_mono (hc : 0 ≤ c) (hd : 0 ≤ D) (hst : s ≤ t) :
    amplitude c D t ≤ amplitude c D s :=
  mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hst
    (neg_nonpos.mpr hd))) hc

theorem difference_lower (h : ClassicalFlow b γ u T L) (hc : 0 ≤ c)
    (hd : 0 ≤ D) (ht : t ∈ Icc (0:ℝ) T) (v : Velocity) :
    -bell c A v ≤ difference u c A D (t,v) := by
  have he := amplitude_mono hc hd ht.1
  simp only [amplitude,mul_zero,exp_zero,mul_one] at he
  have hh : bell (amplitude c D t) A v ≤ bell c A v :=
    mul_le_mul_of_nonneg_right he (exp_pos _).le
  change -bell c A v ≤ u t v - bell (amplitude c D t) A v
  linarith only [hh,h.nonneg t ht v]

theorem difference_continuous (h : ClassicalFlow b γ u T L) (hb : b.Folded)
    (hγ : VerySoft γ) (c A D : ℝ) :
    ContinuousOn (difference u c A D) (Icc 0 T ×ˢ (univ : Set Velocity)) :=
  (h.joint hb hγ).sub (show Continuous (fun z : ℝ × Velocity =>
    bell (amplitude c D z.1) A z.2) by unfold bell amplitude; fun_prop).continuousOn

end Decay

end FengWangKac.Boltzmann
