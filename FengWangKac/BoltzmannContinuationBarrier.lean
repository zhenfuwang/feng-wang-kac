import FengWangKac.BoltzmannContinuationTime

/-! # Exponential upper barrier above the fixed peak threshold -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}

open Appendix.Regularized

def growth (b : Angular) := 2*b.betaTwo + 1

theorem growth_pos (b : Angular) : 0 < growth b := by
  unfold growth
  linarith [b.second_pos]

theorem PeakBound.barrier (h : PeakBound b γ f T m) (hb : b.Folded) (hγ : VerySoft γ)
    (hu : LogSolution b γ u τ c C a A L) (hT : τ ≤ T) (he : u 0 = f)
    (hU : 0 ≤ U) (hU' : m ≤ U) (hi : ∀ v, f v ≤ U)
    (ht : t ∈ Icc 0 τ) (v : Velocity) :
    u t v ≤ exp (growth b * t) * U := by
  let d := growth b
  have hd : 0 ≤ d := (growth_pos b).le
  let g := fun r w => U - exp (-d*r) * u r w
  have hg : ContinuousOn (Function.uncurry g) (Icc 0 τ ×ˢ (univ : Set Velocity)) :=
    continuousOn_const.sub
      ((show Continuous (fun z : ℝ × Velocity => exp (-d*z.1)) by fun_prop).continuousOn.mul (joint hu))
  have hl (r : ℝ) (hr : 0 ≤ r) : exp (-d*r) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) hr)
  have hf : FarNonnegative g τ := by
    apply far_of_tail (slice_first hu.initial 8).nonneg
    intro r hr w
    have hh := (mul_le_of_le_one_left ((hu.slice r hr).density.pos w).le (hl r hr.1)).trans
      ((le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact (slice_first (hu.slice r hr) 8).value w :
        |u r w| ≤ firstPrice C a L 8 * Decay.tail 8 w))
    unfold g
    linarith only [hh,hU]
  have hinit (w) : 0 ≤ g 0 w := by simpa [g,he] using hi w
  by_contra! hv
  have hneg : g t v < 0 := by
    rw [show g t v = U - exp (-d*t)*u t v from rfl,neg_mul,exp_neg,sub_neg,lt_inv_mul_iff₀ (exp_pos _)]
    exact hv
  obtain ⟨r,hr,w,hw,hm⟩ := negative_minimum hg hinit hf ht hneg
  have hr' := Ioc_subset_Icc_self hr
  have hmax (y) : u r y ≤ u r w :=
    (mul_le_mul_iff_right₀ (exp_pos (-d*r))).mp ((sub_le_sub_iff_left U).mp (hm r hr' y))
  have hp := (hu.slice r hr').density.pos w
  have ha := h hT he hu r hr' w hmax (hU'.trans ((sub_neg.mp hw).le.trans
    (mul_le_of_le_one_left hp.le (hl r hr.1.le))))
  have hh := Decay.derivative_at_minimum (P := fun y => g y w) hr.1 hr.2
    ((exponential_derivative (-d) (time_within hu hb hγ hr' w)).const_sub U) (fun _ hy => hm _ hy w)
  have hn := mul_neg_of_pos_of_neg (exp_pos (-d*r))
    (show -d*u r w + softQ b γ (u r) w < 0 by unfold d growth; linarith only [ha,hp])
  linarith only [hh,hn]

end Continuation

end FengWangKac.Boltzmann
