import FengWangKac.BoltzmannCriticalTailEscape

/-! # Angular escape at a crossing with an exterior excess bound -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CriticalTail
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}

theorem Ready.band_lower (h : Ready f γ R) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hM : 0 < M) (hr : 0 < r) (hr' : 2*r ≤ π/2) (ht : 256*R*Superlevel.size M f ≤ r^3)
    (hU : 1 ≤ U) (hw : Expected volume (outer M f U) B)
    (hF : Expected (full b γ).law (leak M f) H₀) (hY : 0 < Y)
    (hy : Y + B ≤ tail M f) :
    bandCost l 1 ν₀ * (r⁻¹)^ν₀ * Y ≤ 2 * retention R U * H₀ := by
  have hs := Superlevel.sample_expected h.density hF
  have hi : Integrable (dispersed γ M f) (angleMeasure b) := hs.integrable.integral_prod_left
  have he : (∫ s, dispersed γ M f s ∂angleMeasure b) ≤ H₀ :=
    (integral_prod _ hs.integrable).symm.trans_le hs.le
  have h₁ : 1/r⁻¹ = r := by simp
  obtain ⟨hk,h₂⟩ := peak_band hb zero_lt_one (inv_pos.mpr hr) (by rwa [h₁])
  rw [h₁] at h₂ hk
  have hj : Integrable ((band r).indicator (fun _ => Y)) (angleMeasure b) :=
    (integrableOn_const hk).integrable_indicator measurableSet_Ioc
  have hc := retention_pos h.radius hU
  have hh : ((band r).indicator (fun _ => Y)) ≤ᵐ[angleMeasure b]
      (fun s => 2 * retention R U * dispersed γ M f s) := by
    filter_upwards [hs.integrable.prod_right_ae] with s hs'
    by_cases hx : s ∈ band r
    · rw [indicator_of_mem hx]
      have hu := h.dispersion hM (show FoldAngle s from ⟨hr.trans hx.1,hx.2.trans hr'⟩)
        hr hx.1.le ht hU hw hs'
      exact le_of_add_le_add_right (hy.trans hu)
    rw [indicator_of_notMem hx]
    exact mul_nonneg (by positivity) (dispersed_nn h.density _ _ _)
  have h₃ := integral_mono_ae hj (hi.const_mul _) hh
  rw [integral_indicator (show MeasurableSet (band r) from measurableSet_Ioc),setIntegral_const,
    smul_eq_mul,integral_const_mul] at h₃
  exact ((mul_le_mul_of_nonneg_right h₂ hY.le).trans h₃).trans
    (mul_le_mul_of_nonneg_left he (by positivity))

theorem band_lower (h : Control f γ R K) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hM : 0 < M) (hr : 0 < r) (hr' : 2*r ≤ π/2) (ht : 256*R*Superlevel.size M f ≤ r^3)
    (hU : 1 ≤ U) (hw : Expected volume (outer M f U) B)
    (hF : Expected (full b γ).law (leak M f) H₀) (hY : 0 < Y)
    (hy : Y + B ≤ tail M f) :
    bandCost l 1 ν₀ * (r⁻¹)^ν₀ * Y ≤ 2 * retention R U * H₀ := by
  exact (of_control h).band_lower hb hM hr hr' ht hU hw hF hY hy

def Drop (f : Velocity → ℝ) (b : Angular) (ν₀ l R K P X M : ℝ) :=
  ∃ r > (0:ℝ), ∃ U ≥ (1:ℝ), 2*r ≤ π/2 ∧
    256*R*(2^P*X*M^(-P)) ≤ r^3 ∧
    Expected volume (outer M f U) (X*M^(1-P)/2) ∧
    2*retention R U*(4*b.betaTwo*K*(2^P+1)) < bandCost l 1 ν₀*(r⁻¹)^ν₀/2

theorem negative (h : Drop (u t) b ν₀ l R K P X M)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (ht : 0 ≤ t)
    (hM : 0 < M) (hX : 0 < X) (hK : 0 < K)
    (ha : Control (u t) γ R Y)
    (hc : CappedLoss.Bound (u t) γ M K)
    (hh : tail (M/2) (u t) ≤ X*(M/2)^(1-P)) (he : tail M (u t) = X*M^(1-P)) :
    applyGate M (u t) (flux b γ (u t)) < 0 := by
  by_contra! hv
  obtain ⟨r,hr,U,hU,hr',hs,hw,hd⟩ := h
  have hp := BalanceTail.pay hl ht hM hK hc hh he hv
  have hR := ha.radius
  have hs' := (mul_le_mul_of_nonneg_left (size_estimate ha.density hM hh)
    (by positivity : 0 ≤ 256*R)).trans hs
  have hz : 0 < X*M^(1-P) := by positivity
  have hf := band_lower ha hb hM hr hr' hs' hU hw hp (half_pos hz)
    (by linarith only [he])
  exact (mul_lt_mul_of_pos_right hd hz).not_ge (by linarith only [hf])

end CriticalTail
end FengWangKac.Boltzmann.Continuation.Viscosity
