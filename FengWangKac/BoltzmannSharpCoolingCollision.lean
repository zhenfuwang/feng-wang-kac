import FengWangKac.BoltzmannSharpCoolingClip
import FengWangKac.BoltzmannMorreyCollision

/-! # An angular deficit from a bounded subdensity at a maximum -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SharpCooling
open LocalMass.Kato LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
open Morrey Relaxation Frozen.Portion
variable {X₁ Z₁ U₂ N₁ B₁ B₂ M₁ M₀ a₁ a₂ C₁ c₁ L₁ c₂ T₁ D₂ τ₁ η₂ ε₂ : ℝ}
variable {q₀ q₁ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}

def damp (m R : ℝ) := m/(2*(1+R)^3)

theorem damp_pos (hm : 0 < m) (hR : 0 < R) : 0 < damp m R := by
  unfold damp
  positivity

theorem lower (h : Reserve f m R) (hγ : VerySoft γ) (hs : FoldAngle s)
    (hf : PositiveDensity f) (hc : Continuous f) (hm : ∀ w, f w ≤ f v)
    (hr : 0 < r) (ha : s ∈ band r)
    (he : 16*Morrey.mass v (span R * bracket v * r) f ≤ m*f v*r^3) :
    damp m R * f v / bracket v^3 ≤ deficit γ f v s := by
  have hp := hf.pos v
  have hv := bracket_pos v
  have hR := h.radius
  have h₀ := h.floor
  have ht : 0 < tan (s/2) := by linarith [tan_lower hs,hs.1]
  have hu : r ≤ 2*tan (s/2) := by linarith only [tan_lower hs,ha.1]
  have he' : (1/f v) * ((tan (s/2)^3)⁻¹ * Morrey.mass v (span R * bracket v * r) f) ≤ m/2 := by
    field_simp
    linarith only [he,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hu 3) (mul_pos h₀ hp).le]
  have hi : m/2 ≤ ((1+R)^3 * bracket v^3/f v) * deficit γ f v s := by
    linarith only [compare_reserve h hγ hs ha.2 hf hc hm,he']
  rw [div_mul_eq_mul_div,le_div_iff₀ hp] at hi
  unfold damp
  field_simp
  linarith only [hi]

theorem drift_bound (h : Reserve f m R) (hγ : VerySoft γ) (hs : FoldAngle s)
    (hf : PositiveDensity f) (hc : Continuous f) (hm : ∀ w, f w ≤ f v)
    (hr : 0 < r) (hsmall : 16*Morrey.mass v (span R * bracket v * r) f ≤ m*f v*r^3) :
    Decay.angularDrift γ f v s ≤ 4*(f v*loss γ f v)*sin s^2 -
      (band r).indicator (fun _ => damp m R * f v / bracket v^3) s := by
  refine (drift hγ hs hf hc hm).trans (sub_le_sub le_rfl ?_)
  by_cases hh : s ∈ band r
  · rw [indicator_of_mem hh]
    exact lower h hγ hs hf hc hm hr hh hsmall
  rw [indicator_of_notMem hh]
  exact deficit_nonneg γ hf hm s

theorem collision (h : Reserve f m R) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hf : LogSlice f c C a A L)
    (hm : ∀ w, f w ≤ f v)
    (hr : 0 < r) (hsmall : 16*Morrey.mass v (span R * bracket v * r) f ≤ m*f v*r^3) (he : 2*r ≤ π/2) :
    2*softQ b γ f v ≤ 4*(f v*loss γ f v)*b.betaTwo -
      (bandCost l 1 ν₀ * r^(-ν₀)) * (damp m R * f v / bracket v^3) := by
  have hp := hf.density.pos v
  have hv := bracket_pos v
  have hd := damp_pos h.floor h.radius
  have hl : 0 ≤ loss γ f v := integral_nonneg (fun _ => (hf.density.pos _).le)
  obtain ⟨hi,hq⟩ := Spread.log_frame hf hb.folded hγ v
  have hm' := peak_band hb (show (0:ℝ)<1 by norm_num) (inv_pos.mpr hr)
    (by rw [one_div,inv_inv]; exact he)
  rw [one_div,inv_inv,Real.inv_rpow hr.le,← Real.rpow_neg hr.le] at hm'
  obtain ⟨ht,hs⟩ := hm'
  have hx := angleMeasure_expected b
  have hu := (integrableOn_const (C := damp m R * f v / bracket v^3) ht).integrable_indicator
    (show MeasurableSet (band r) from measurableSet_Ioc)
  have ha := integral_mono_ae hi ((hx.integrable.const_mul (4*(f v*loss γ f v))).sub' hu)
    ((angleMeasure_range hb.folded).mono fun _ hs =>
      drift_bound h hγ hs hf.density hf.continuous hm hr hsmall)
  rw [integral_sub (hx.integrable.const_mul _) hu,integral_const_mul,
    integral_indicator (show MeasurableSet (band r) from measurableSet_Ioc),setIntegral_const,
    smul_eq_mul] at ha
  rw [hq,← mul_assoc,show (2:ℝ)*(1/2) = 1 by norm_num,one_mul]
  exact ha.trans (sub_le_sub
    (mul_le_mul_of_nonneg_left hx.le (by positivity)) (mul_le_mul_of_nonneg_right hs (by positivity)))

end SharpCooling
end FengWangKac.Boltzmann.Continuation.Viscosity
