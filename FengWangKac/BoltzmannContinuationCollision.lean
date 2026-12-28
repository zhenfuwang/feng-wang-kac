import FengWangKac.BoltzmannContinuationBand
import FengWangKac.BoltzmannSpreadFrame

/-! # Integrated collision estimate at a large spatial peak -/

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

theorem Cuts.collision (h : Cuts K B R U) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hf : LogSlice f c C a A L)
    (hm : ∀ w, f w ≤ f v) (hk : Expected volume (Relaxation.weight 2 f) K)
    (hB : Expected volume (fun v => f v^3) B) (he : 2*(U/f v) ≤ π/2) :
    2*softQ b γ f v ≤ 4*(f v*loss γ f v)*b.betaTwo -
      (bandCost l U ν₀ * f v^ν₀) * (damping R * f v / bracket v^3) := by
  have hp := hf.density.pos v
  have hv := bracket_pos v
  have hd := damping_pos h.radius
  have hl : 0 ≤ loss γ f v := integral_nonneg (fun _ => (hf.density.pos _).le)
  obtain ⟨hi,hq⟩ := Spread.log_frame hf hb.folded hγ v
  obtain ⟨ht,hs⟩ := peak_band hb h.angular hp he
  have hx := angleMeasure_expected b
  have hu := (integrableOn_const (C := damping R * f v / bracket v^3) ht).integrable_indicator
    (show MeasurableSet (band (U/f v)) from measurableSet_Ioc)
  have ha := integral_mono_ae hi ((hx.integrable.const_mul (4*(f v*loss γ f v))).sub' hu)
    ((angleMeasure_range hb.folded).mono fun _ hs =>
      h.drift_bound hγ hs hf.density hf.continuous hm hk hB)
  rw [integral_sub (hx.integrable.const_mul _) hu,integral_const_mul,
    integral_indicator (show MeasurableSet (band (U/f v)) from measurableSet_Ioc),setIntegral_const,
    smul_eq_mul] at ha
  rw [hq,← mul_assoc,show (2:ℝ)*(1/2) = 1 by norm_num,one_mul]
  exact ha.trans (sub_le_sub
    (mul_le_mul_of_nonneg_left hx.le (by positivity)) (mul_le_mul_of_nonneg_right hs (by positivity)))

end Continuation

end FengWangKac.Boltzmann
