import FengWangKac.BoltzmannAdaptiveMeanCriterion
import FengWangKac.BoltzmannCriticalMissGrid

/-! # Long intervals of large rescaled distribution functions -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LossWindow
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap
open Comparison hiding remainder
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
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
open CriticalTail
open HighTail (index index_mem)
variable {F₁ : ℝ → ℝ} {e W₂ D₂ a₃ X₁ H₃ ζ₀ : ℝ}
variable {J₀ J₁ H₄ H₅ M₀ ε₀ : ℝ}
open HighTail (Weak)
namespace Critical
open LocalMass.Kato.InteriorTrace.CriticalBand.Adaptive
variable {p₁ q₁ w₀ ε₁ ε₂ κ₀ η₀ η₁ z₂ d₃ A₁ B₀ D₃ r₁ r₂ ι₀ θ₀ : ℝ}

/-- The high density cutoff and the comparison bound are evaluated at the
observed lag, not at an unknown frequency of the solution. -/
def Good (u : ℝ → Velocity → ℝ) (T A p q C K r : ℝ) : Prop :=
  ∀ L > C*(1/r)^(1/A), L^p * volume.real {v | L < u (T-r) v} ≤ K*(1/r)^q

theorem convert_lag (hH : 0 < H) (hR : 0 < R) (h : H/R ≤ r)
    (hC : 0 < C) (hq : 0 ≤ q₁) :
    C*(1/r)^q₁ ≤ C/H^q₁*R^q₁ := by
  have hr := (div_pos hH hR).trans_le h
  have hx : 1/r ≤ R/H := by
    rw [div_le_div_iff₀ hr hH,one_mul,mul_comm]
    exact (div_le_iff₀ hR).mp h
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hx hq) hC.le).trans_eq ?_
  rw [Real.div_rpow hR.le hH.le]
  ring

theorem bad_ratios (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) (hs : ¬ LocallyBounded u T)
    (hp : 2 ≤ p₁) (hq : 0 ≤ q₁) (hscale : q₁*ν₀ = p₁*(3+γ+ν₀)-3)
    (hstop : q₁*index γ < 1) (hC : 0 < C) (hF : 0 < F₀) (hB : 1 ≤ B) :
    ∃ᶠ s in 𝓝[>] (0:ℝ), ∀ r ∈ Icc s (B*s), ¬ Good u T (-γ-2) p₁ q₁ C F₀ r := by
  have hv := hb.exponent.1
  let P := 3/(3+γ+ν₀)
  have he : P*(3+γ+ν₀) = 3 := div_mul_cancel₀ _ (by linarith [S.soft.1])
  have hp' : 3 < P := LocalMass.Kato.InteriorTrace.CriticalBand.exponent_gt S.soft hv hc
  have hp₀ : 0 < P := by linarith
  have ha : 0 < BalanceTail.exponent γ P := by rw [CriticalWindow.exponent_eq he]; positivity
  obtain ⟨K,hk⟩ := BalanceTail.prices γ P (Fisher.information f) ha
  obtain ⟨d,hd,H,hH,hc',hD⟩ := widths ha hk.positive hB b
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (sub_pos.mpr hstop)).eventually
      (eventually_ge_atTop ((F₀/H^q₁)/threshold p₁)))
  have h₀ := wide_detect hl hb hc ht ((mean_criterion hl hb hc ht).not.mpr hs) hp'.le he ha
    hk hH hd hc' hD (div_pos hC (show 0 < H^(1/(-γ-2)) by positivity)) Z
  have ht' : Tendsto (fun R : ℝ => H/R) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id,
      (eventually_gt_atTop 0).mono fun _ h => div_pos hH h⟩
  by_contra hn
  rw [not_frequently] at hn
  obtain ⟨R,⟨M,hM,X,hX,hX',hR,hg,hh⟩,hn'⟩ := (h₀.and_eventually (ht'.eventually hn)).exists
  apply hn'
  intro r hr h
  have hr' : r ≤ B*H/R := by rw [mul_div_assoc]; exact hr.2
  obtain ⟨hy,hy'⟩ := Lasts.sampled hh hr.1 hr'
  obtain ⟨L,hL,hh'⟩ := gain (hl.density _ hy) hp₀ he hp hscale
    (one_pos.trans_le hX) hM hR ((div_le_iff₀' (threshold_pos p₁)).mp (hZ _ hX')) hy'
  have hR' : 0 < R := hR.symm ▸ frequency_pos (one_pos.trans_le hX) hM _ _
  have hA : 0 < -γ-2 := by linarith
  have h₁ := convert_lag hH hR' hr.1 hC (one_div_pos.mpr hA).le
  exact hh'.not_ge ((h L (h₁.trans_lt (hg.trans_le hL))).trans (convert_lag hH hR' hr.1 hF hq))

end Critical
end LossWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
