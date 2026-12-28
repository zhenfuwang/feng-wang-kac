import FengWangKac.BoltzmannAppendixOrbitTime

/-! # A Gaussian lower bound independent of the angular regularization -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}

/-- Contact with the difference from a Gaussian avoids taking a minimum of
a quotient that grows at infinity. -/
theorem Orbit.gaussian_compare (h : Orbit b γ u T s) (hb : b.Folded)
    (hB : ∀ t ∈ Icc (0:ℝ) T, ∀ v, u t v ≤ B) (hc : 0 < c) (ha : 0 < A)
    (hi : ∀ v, bell c A v ≤ u 0 v) (hd : Decay.loss b γ B A < d)
    (ht : t ∈ Icc (0:ℝ) T) (v : Velocity) : bell (amplitude c d t) A v ≤ u t v := by
  have h₀ := left_mem_Icc.mpr h.time
  have hB' := (h.positive h₀ 0).le.trans (hB 0 h₀ 0)
  have hp := (Decay.loss_nonneg b γ hB' ha.le).trans hd.le
  have hj : ContinuousOn (Decay.difference u c A d) (Icc 0 T ×ˢ (univ : Set Velocity)) :=
    h.joint.sub (show Continuous (fun z : ℝ × Velocity =>
      bell (amplitude c d z.1) A z.2) by unfold bell amplitude; fun_prop).continuousOn
  have hl (r) (hr : r ∈ Icc (0:ℝ) T) (w : Velocity) :
      -bell c A w ≤ Decay.difference u c A d (r,w) := by
    have he := amplitude_mono hc.le hp hr.1
    simp only [amplitude,mul_zero,exp_zero,mul_one] at he
    have hh : bell (amplitude c d r) A w ≤ bell c A w :=
      mul_le_mul_of_nonneg_right he (exp_pos _).le
    change -bell c A w ≤ u r w - bell (amplitude c d r) A w
    linarith only [hh,h.positive hr w]
  by_contra! hv
  obtain ⟨r,hr,w,hw,hmin⟩ := attained hj ha hl ht (show Decay.difference u c A d (t,v) < 0 from
    sub_neg.mpr hv)
  have hr' : 0 < r := by
    rcases hr.1.eq_or_lt with he|he
    · subst r
      simp only [Decay.difference,amplitude,mul_zero,exp_zero,mul_one] at hw
      linarith only [hw,hi w]
    exact he
  obtain ⟨_,hf⟩ := h.second
  have htr := amplitude_pos hc d r
  have hh : Contact (u r) (amplitude c d r) A w := hmin r hr
  have hq := hh.collision_lower (k := 4) htr.le ha.le (h.background hr (hB r hr))
    (hf r hr) (by decide) hb h.soft
  have he := derivative_at_minimum (P := fun y => Decay.difference u c A d (y,w)) hr' hr.2
    ((h.derivative hr w).sub (gaussian_derivative w c d A r).hasDerivWithinAt)
    (fun y hy => hmin y hy w)
  have hu : 0 < bell (amplitude c d r) A w := mul_pos htr (exp_pos _)
  linarith only [he,hq,mul_lt_mul_of_pos_right hd hu]

theorem Orbit.gaussian_lower {b₀ : Angular} (h : Orbit b γ u T s) (hb : b.Folded)
    (hdom : angleMeasure b ≤ angleMeasure b₀) (hB : ∀ t ∈ Icc (0:ℝ) T, ∀ v, u t v ≤ B)
    (hc : 0 < c) (ha : 0 < A) (hi : ∀ v, bell c A v ≤ u 0 v)
    (ht' : T ≤ T₀) (ht : t ∈ Icc (0:ℝ) T) (v : Velocity) :
    bell (amplitude c (Decay.loss b₀ γ B A+1) T₀) A v ≤ u t v := by
  have h₀ := left_mem_Icc.mpr h.time
  have hB' := (h.positive h₀ 0).le.trans (hB 0 h₀ 0)
  have hd : Decay.loss b γ B A < Decay.loss b₀ γ B A + 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (second_mono hdom)
      (mul_nonneg (by positivity : 0 ≤ 4*A) (momentCost_nonneg γ hB' zero_le_one)))
      (lt_add_one _)
  have hp := add_nonneg (Decay.loss_nonneg b₀ γ hB' ha.le) zero_le_one
  exact (mul_le_mul_of_nonneg_right (amplitude_mono hc.le hp (ht.2.trans ht')) (exp_pos _).le).trans
    (h.gaussian_compare hb hB hc ha hi hd ht v)

end Regularized
end Appendix

end FengWangKac.Boltzmann
