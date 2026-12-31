import FengWangKac.BoltzmannStabilityTransform

/-! # An a priori bound from a perturbed linear growth law at the spatial maximum -/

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
namespace Stability

variable {γ₀ γ₁ γ₂ : ℝ}

open Appendix.Regularized

theorem barrier (hb : b.Folded) (hγ : VerySoft γ)
    (hu : LogSolution b γ u τ c C a A L) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (h : ∀ r ∈ Icc 0 τ, ∀ v, (∀ w, u r w ≤ u r v) →
      softQ b γ (u r) v < K * u r v * (1+δ*u r v))
    (hU : 0 ≤ U) (hi : ∀ v, u 0 v ≤ U)
    (ht : t ∈ Icc 0 τ) (v : Velocity) :
    damp δ (u t v) ≤ exp (K*t) * U := by
  let g := fun r w => U - exp (-(K*r)) * damp δ (u r w)
  have hc : ContinuousOn (fun r : ℝ => K*r) (Icc 0 τ) := (continuous_const.mul continuous_id).continuousOn
  have hp (r) (hr : r ∈ Icc 0 τ) (w) := (hu.slice r hr).density.pos w
  have hd : ContinuousOn (Function.uncurry (fun r w => damp δ (u r w)))
      (Icc 0 τ ×ˢ (univ : Set Velocity)) := by
    refine (joint hu).div (continuousOn_const.add (continuousOn_const.mul (joint hu))) ?_
    intro x hx
    have h₀ := hp _ hx.1 x.2
    change 1+δ*u x.1 x.2 ≠ 0
    positivity
  have hg : ContinuousOn (Function.uncurry g) (Icc 0 τ ×ˢ (univ : Set Velocity)) :=
    continuousOn_const.sub ((Real.continuous_exp.comp_continuousOn
      (hc.comp continuous_fst.continuousOn
        (show MapsTo Prod.fst (Icc 0 τ ×ˢ (univ : Set Velocity)) (Icc 0 τ) from
          fun _ hx => hx.1)).neg).mul hd)
  have hl (r : ℝ) (hr : r ∈ Icc 0 τ) : exp (-(K*r)) ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hK hr.1))
  have hf : FarNonnegative g τ := by
    apply far_of_tail (slice_first hu.initial 8).nonneg
    intro r hr w
    have ha := (hp r hr w).le
    have hh := (mul_le_of_le_one_left (damp_nonneg hδ ha) (hl r hr)).trans
      ((damp_le hδ ha).trans ((le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact (slice_first (hu.slice r hr) 8).value w :
        |u r w| ≤ firstPrice C a L 8 * Decay.tail 8 w)))
    unfold g
    linarith only [hh,hU]
  have hinit (w) : 0 ≤ g 0 w := by
    simpa [g] using (damp_le hδ (hu.initial.density.pos w).le).trans (hi w)
  by_contra! hv
  have hneg : g t v < 0 := by
    rw [show g t v = U - exp (-(K*t))*damp δ (u t v) from rfl,
      exp_neg,sub_neg,lt_inv_mul_iff₀ (exp_pos _)]
    exact hv
  obtain ⟨r,hr,w,_,hm⟩ := negative_minimum hg hinit hf ht hneg
  have hr' := Ioc_subset_Icc_self hr
  have hmax (y) : u r y ≤ u r w :=
    damp_mono hδ (hp _ hr' y).le (hp _ hr' w).le
      ((mul_le_mul_iff_right₀ (exp_pos (-(K*r)))).mp ((sub_le_sub_iff_left U).mp (hm r hr' y)))
  have ha := damp_rate hδ (hp _ hr' w).le (h r hr' w hmax)
  have hj : HasDerivWithinAt (fun y => K*y) K (Icc 0 τ) r := by
    simpa using (hasDerivWithinAt_id r (Icc 0 τ)).const_mul K
  have hh := Decay.derivative_at_minimum (P := fun y => g y w) hr.1 hr.2
    ((Critical.derivative hj
      (damp_deriv hδ (hp _ hr' w).le (time_within hu hb hγ hr' w))).const_sub U)
    (fun _ hy => hm _ hy w)
  have hn := mul_neg_of_pos_of_neg (exp_pos (-(K*r)))
    (show -K*damp δ (u r w) + softQ b γ (u r) w/(1+δ*u r w)^2 < 0 by linarith only [ha])
  linarith only [hh,hn]

end Stability
end Continuation
end FengWangKac.Boltzmann
