import FengWangKac.BoltzmannContinuationCuts

/-! # Angular drift at a spatial maximum of the density -/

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

theorem drift_eq (hγ : VerySoft γ) (hf : Decay.Background f C) (hs : FoldAngle s)
    (v : Velocity) :
    Decay.angularDrift γ f v s = 2*(gainFactor γ s - 1)*(f v * loss γ f v) -
      gainFactor γ s * (deficit γ f v s + deficit γ f v (-s)) := by
  have hn : 0 < cos (-s/2) := by rw [neg_div,Real.cos_neg]; exact hs.half_pos
  have he : gainFactor γ (-s) = gainFactor γ s := by rw [gainFactor,neg_div,cos_neg,gainFactor]
  rw [Decay.angularDrift,integral_add (hf.change_int hγ hs.half_pos v) (hf.change_int hγ hn v),
    hf.integral_change hγ hs.half_pos v,hf.integral_change hγ hn v,he,
    deficit_eq hγ hf,deficit_eq hγ hf]
  unfold Decay.incomingMass loss
  rw [integral_const_mul]
  ring

theorem drift (hγ : VerySoft γ) (hs : FoldAngle s) (hf : PositiveDensity f)
    (hc : Continuous f) (hm : ∀ w, f w ≤ f v) :
    Decay.angularDrift γ f v s ≤ 4*(f v*loss γ f v)*sin s^2 - deficit γ f v s := by
  have hd : Decay.Background f (f v) :=
    ⟨hc,fun w => (hf.pos w).le,hm,hf.integrable,hf.mass.le⟩
  rw [drift_eq hγ hd hs]
  apply sub_le_sub
  · have hi : 0 ≤ loss γ f v := integral_nonneg fun _ => (hf.pos _).le
    have hh := (le_abs_self _).trans (hs.gain_defect hγ)
    linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg (hf.pos v).le hi)]
  have hp := deficit_nonneg γ hf hm s
  have hn := deficit_nonneg γ hf hm (-s)
  exact (le_add_of_nonneg_right hn).trans (le_mul_of_one_le_left (add_nonneg hp hn) (hs.gain_ge hγ))

def band (δ : ℝ) := Ioc δ (2*δ)

theorem Cuts.drift_bound (h : Cuts K B R A) (hγ : VerySoft γ) (hs : FoldAngle s)
    (hf : PositiveDensity f) (hc : Continuous f) (hm : ∀ w, f w ≤ f v)
    (hk : Expected volume (Relaxation.weight 2 f) K)
    (hb : Expected volume (fun v => f v^3) B) :
    Decay.angularDrift γ f v s ≤ 4*(f v*loss γ f v)*sin s^2 -
      (band (A/f v)).indicator (fun _ => damping R * f v / bracket v^3) s := by
  refine (drift hγ hs hf hc hm).trans (sub_le_sub le_rfl ?_)
  by_cases hh : s ∈ band (A/f v)
  · rw [indicator_of_mem hh]
    exact h.lower hγ hs hf hc hm hk hb hh.1.le
  rw [indicator_of_notMem hh]
  exact deficit_nonneg γ hf hm s

end Continuation

end FengWangKac.Boltzmann
