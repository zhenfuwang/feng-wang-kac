import FengWangKac.BoltzmannMorreyComparison

/-! # Angular dissipation from a single localized mass bound -/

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
namespace Morrey

theorem drift_bound (h : Cuts K B R U) (hγ : VerySoft γ) (hs : FoldAngle s)
    (hf : PositiveDensity f) (hc : Continuous f) (hm : ∀ w, f w ≤ f v)
    (hk : Expected volume (Relaxation.weight 2 f) K)
    (hb : Expected volume (fun v => f v^3) B)
    (hr : 0 < r) (hsmall : 64*R*mass v (span R * bracket v * r) f ≤ f v*r^3) :
    Decay.angularDrift γ f v s ≤ 4*(f v*loss γ f v)*sin s^2 -
      (band r).indicator (fun _ => damping R * f v / bracket v^3) s := by
  refine (drift hγ hs hf hc hm).trans (sub_le_sub le_rfl ?_)
  by_cases hh : s ∈ band r
  · rw [indicator_of_mem hh]
    exact lower h hγ hs hf hc hm hk hb hr hh hsmall
  rw [indicator_of_notMem hh]
  exact deficit_nonneg γ hf hm s

theorem collision (h : Cuts K B R U) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hf : LogSlice f c C a A L)
    (hm : ∀ w, f w ≤ f v) (hk : Expected volume (Relaxation.weight 2 f) K)
    (hB : Expected volume (fun v => f v^3) B)
    (hr : 0 < r) (hsmall : 64*R*mass v (span R * bracket v * r) f ≤ f v*r^3) (he : 2*r ≤ π/2) :
    2*softQ b γ f v ≤ 4*(f v*loss γ f v)*b.betaTwo -
      (bandCost l 1 ν₀ * r^(-ν₀)) * (damping R * f v / bracket v^3) := by
  have hp := hf.density.pos v
  have hv := bracket_pos v
  have hd := damping_pos h.radius
  have hl : 0 ≤ loss γ f v := integral_nonneg (fun _ => (hf.density.pos _).le)
  obtain ⟨hi,hq⟩ := Spread.log_frame hf hb.folded hγ v
  have hm' := peak_band hb (show (0:ℝ)<1 by norm_num) (inv_pos.mpr hr)
    (by rw [one_div,inv_inv]; exact he)
  rw [one_div,inv_inv,Real.inv_rpow hr.le,← Real.rpow_neg hr.le] at hm'
  obtain ⟨ht,hs⟩ := hm'
  have hx := angleMeasure_expected b
  have hu := (integrableOn_const (C := damping R * f v / bracket v^3) ht).integrable_indicator
    (show MeasurableSet (band r) from measurableSet_Ioc)
  have ha := integral_mono_ae hi ((hx.integrable.const_mul (4*(f v*loss γ f v))).sub' hu)
    ((angleMeasure_range hb.folded).mono fun _ hs =>
      drift_bound h hγ hs hf.density hf.continuous hm hk hB hr hsmall)
  rw [integral_sub (hx.integrable.const_mul _) hu,integral_const_mul,
    integral_indicator (show MeasurableSet (band r) from measurableSet_Ioc),setIntegral_const,
    smul_eq_mul] at ha
  rw [hq,← mul_assoc,show (2:ℝ)*(1/2) = 1 by norm_num,one_mul]
  exact ha.trans (sub_le_sub
    (mul_le_mul_of_nonneg_left hx.le (by positivity)) (mul_le_mul_of_nonneg_right hs (by positivity)))

end Morrey
end Continuation
end FengWangKac.Boltzmann
