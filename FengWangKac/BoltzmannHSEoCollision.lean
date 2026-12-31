import FengWangKac.BoltzmannHSEoOrder

/-! # Uniform loss and damping at a spatial maximum -/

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

theorem collision (h : Dominates b b' Y) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hf : LogSlice f c C a A L) (hr : 0 < r) (he : 2*r ≤ π/2)
    (hp : 0 ≤ P)
    (hd : ∀ s, FoldAngle s → Decay.angularDrift γ f v s ≤
      4*(f v*loss γ f v)*sin s^2 - (band r).indicator (fun _ => P) s) :
    2*softQ b' γ f v ≤ 4*(f v*loss γ f v)*Y -
      (bandCost l 1 ν₀ * r^(-ν₀)) * P := by
  have hv := hf.density.pos v
  have hl : 0 ≤ loss γ f v := integral_nonneg (fun _ => (hf.density.pos _).le)
  obtain ⟨hi,hq⟩ := Spread.log_frame hf h.folded hγ v
  obtain ⟨ht,hs⟩ := h.band_mass hb hr he
  have hx := angleMeasure_expected b'
  have hu := (integrableOn_const (C := P) ht).integrable_indicator
    (show MeasurableSet (band r) from measurableSet_Ioc)
  have ha := integral_mono_ae hi ((hx.integrable.const_mul (4*(f v*loss γ f v))).sub' hu)
    ((angleMeasure_range h.folded).mono hd)
  rw [integral_sub (hx.integrable.const_mul _) hu,integral_const_mul,
    integral_indicator (show MeasurableSet (band r) from measurableSet_Ioc),setIntegral_const,
    smul_eq_mul] at ha
  rw [hq,← mul_assoc,show (2:ℝ)*(1/2) = 1 by norm_num,one_mul]
  exact ha.trans (sub_le_sub (mul_le_mul_of_nonneg_left (hx.le.trans h.upper) (by positivity))
    (mul_le_mul_of_nonneg_right hs hp))

theorem upper (h : Dominates b b' Y) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hf : LogSlice f c C a A L) (hm : ∀ w, f w ≤ f v) :
    2*softQ b' γ f v ≤ 4*(f v*loss γ f v)*Y := by
  have he : 2*((1:ℝ)/4) ≤ π/2 := by linarith [Real.two_le_pi]
  refine le_trans (collision h hb hγ hf (by norm_num) he le_rfl (fun s hs => ?_))
    (by rw [mul_zero,sub_zero])
  refine (drift hγ hs hf.density hf.continuous hm).trans (sub_le_sub le_rfl ?_)
  simpa using deficit_nonneg γ hf.density hm s


end FengWangKac.Boltzmann.Continuation.Partial
