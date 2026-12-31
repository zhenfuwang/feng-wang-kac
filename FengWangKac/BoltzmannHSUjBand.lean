import FengWangKac.BoltzmannHSUjRecoil

/-! # Strong angular damping of very fast peaks -/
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
namespace Late
open Critical
variable {γ₀ γ₁ γ₂ : ℝ}

theorem fast_lower (h : Cuts K (B) R U) (hγ : VerySoft γ) (hs : FoldAngle s)
    (hs' : s ≤ 1/8) (hf : PositiveDensity f) (hc : Continuous f) (hm : ∀ w, f w ≤ f v)
    (hk : Expected volume (Relaxation.weight 2 f) K) (hb : Expected volume (fun w => f w^3) B)
    (hP : Expected volume (Relaxation.weight (4*j) f) K') (hP' : 2^(4*j)*K' ≤ B)
    (hm' : f v^2 ≤ bracket v^j)
    (hvR : R ≤ bracket v) (ha : U/(f v * bracket v^j) ≤ s) :
    damping R * f v / bracket v^3 ≤ deficit γ f v s := by
  have hp := hf.pos v
  have hv := bracket_pos v
  have hR := h.radius
  have hz : 0 < f v * bracket v^j := by positivity
  have hi : 1/2 ≤ (2*((1+R)^3 * bracket v^3)/f v) * deficit γ f v s := by
    linarith only [fast_comparison hγ hs hs' hR hf hc hm hk hb hP hP' hm' hvR,h.errors hz hs ha]
  rw [div_mul_eq_mul_div,le_div_iff₀ hp] at hi
  unfold damping
  field_simp
  linarith only [hi]

theorem fast_drift (h : Cuts K (B) R U) (hγ : VerySoft γ) (hs : FoldAngle s)
    (hf : PositiveDensity f) (hc : Continuous f) (hm : ∀ w, f w ≤ f v)
    (hk : Expected volume (Relaxation.weight 2 f) K) (hb : Expected volume (fun w => f w^3) B)
    (hP : Expected volume (Relaxation.weight (4*j) f) K') (hP' : 2^(4*j)*K' ≤ B)
    (hm' : f v^2 ≤ bracket v^j)
    (hvR : R ≤ bracket v) (ha : 2*(U/(f v * bracket v^j)) ≤ 1/8) :
    Decay.angularDrift γ f v s ≤ 4*(f v*Continuation.loss γ f v)*sin s^2 -
      (band (U/(f v * bracket v^j))).indicator (fun _ => damping R * f v / bracket v^3) s := by
  refine (drift hγ hs hf hc hm).trans (sub_le_sub le_rfl ?_)
  by_cases hh : s ∈ band (U/(f v * bracket v^j))
  · rw [indicator_of_mem hh]
    exact fast_lower h hγ hs (hh.2.trans ha) hf hc hm hk hb hP hP' hm' hvR hh.1.le
  rw [indicator_of_notMem hh]
  exact deficit_nonneg γ hf hm s

theorem fast_collision (h : Cuts K (B) R U) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hf : LogSlice f c C a A L)
    (hm : ∀ w, f w ≤ f v) (hk : Expected volume (Relaxation.weight 2 f) K)
    (hB : Expected volume (fun w => f w^3) B)
    (hP : Expected volume (Relaxation.weight (4*j) f) K') (hP' : 2^(4*j)*K' ≤ B)
    (hm' : f v^2 ≤ bracket v^j) (hvR : R ≤ bracket v)
    (he : 2*(U/(f v * bracket v^j)) ≤ 1/8) :
    2*softQ b γ f v ≤ 4*(f v*Continuation.loss γ f v)*b.betaTwo -
      (bandCost l U ν₀ * (f v * bracket v^j)^ν₀) * (damping R * f v / bracket v^3) := by
  have hp := hf.density.pos v
  have hv := bracket_pos v
  have hd := damping_pos h.radius
  have hl : 0 ≤ Continuation.loss γ f v := integral_nonneg (fun _ => (hf.density.pos _).le)
  obtain ⟨hi,hq⟩ := Spread.log_frame hf hb.folded hγ v
  obtain ⟨ht,hs⟩ := peak_band hb h.angular (mul_pos hp (pow_pos hv j))
    (he.trans (by linarith only [Real.two_le_pi]))
  have hx := angleMeasure_expected b
  have hu := (integrableOn_const (C := damping R * f v / bracket v^3) ht).integrable_indicator
    (show MeasurableSet (band (U/(f v * bracket v^j))) from measurableSet_Ioc)
  have ha := integral_mono_ae hi
    ((hx.integrable.const_mul (4*(f v*Continuation.loss γ f v))).sub' hu)
    ((angleMeasure_range hb.folded).mono fun _ hs =>
      fast_drift h hγ hs hf.density hf.continuous hm hk hB hP hP' hm' hvR he)
  rw [integral_sub (hx.integrable.const_mul _) hu,integral_const_mul,integral_indicator
    (show MeasurableSet (band (U/(f v * bracket v^j))) from measurableSet_Ioc),setIntegral_const,
    smul_eq_mul] at ha
  rw [hq,← mul_assoc,show (2:ℝ)*(1/2) = 1 by norm_num,one_mul]
  exact ha.trans (sub_le_sub
    (mul_le_mul_of_nonneg_left hx.le (by positivity)) (mul_le_mul_of_nonneg_right hs (by positivity)))

end Late
end Continuation
end FengWangKac.Boltzmann
