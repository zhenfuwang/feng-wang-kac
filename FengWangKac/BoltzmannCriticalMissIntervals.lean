import FengWangKac.BoltzmannCriticalMissDetect
import FengWangKac.BoltzmannCriticalMissGain

/-! # Arbitrarily large weak mixed thresholds on complete time intervals -/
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

theorem intervals (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) (hs : ¬ BoundedMean u (-γ-ν₀) ν₀ T)
    (hp : 3 ≤ P) (he : P*(3+γ+ν₀) = 3) (ha : 0 < BalanceTail.exponent γ P)
    (hk : Prices γ P (Fisher.information f) K)
    (hp₁ : 2 ≤ p₁) (hscale : q₁*ν₀ = p₁*(3+γ+ν₀)-3) (hstop : q₁*index γ < 1)
    (hu : U < T) (hC : 0 < C) (F₀ : ℝ) :
    ∃ᶠ R : ℝ in atTop, ∃ t ∈ Ico (T-1/R) T, Icc (t-length b γ P K 1/R) t ⊆
      MixedWindow.large u U T p₁ q₁ 0 (-γ-2) C F₀ R := by
  let c := length b γ P K 1
  have h₀ := threshold_pos p₁
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (sub_pos.mpr hstop)).eventually (eventually_ge_atTop (F₀/threshold p₁)))
  have hd := detect hl hb hc ht hs hp he ha hk one_pos hC Z
  have ht' : Tendsto (fun R : ℝ => (1+c)/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply (hd.and_eventually (ht'.eventually (gt_mem_nhds (sub_pos.mpr hu)))).mono
  rintro R ⟨⟨M,hM,X,hX,hX',hr,hg,t,ht₀,hn,hh⟩,hu'⟩
  refine ⟨t,ht₀,?_⟩
  intro s hs'
  have hf := hl.density s (hn.trans hs'.1)
  obtain ⟨L,hL,hL'⟩ := gain hf (by linarith : 0 < P) he hp₁ hscale
    (one_pos.trans_le hX) hM hr ((div_le_iff₀' h₀).mp (hZ X hX')) (hh s hs')
  rw [add_div] at hu'
  change (1:ℝ)/R + length b γ P K 1/R < T-U at hu'
  refine ⟨⟨by linarith only [hu',ht₀.1,hs'.1],hs'.2.trans ht₀.2.le⟩,L,hg.trans_le hL,?_⟩
  simpa only [MixedWindow.high,zero_div,Real.rpow_zero,one_mul] using hL'

end Critical
end LossWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
