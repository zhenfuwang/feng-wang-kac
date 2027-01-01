import FengWangKac.BoltzmannCriticalMissAllHeights
import FengWangKac.BoltzmannCriticalMissLevel
import FengWangKac.BoltzmannCriticalMissRatio

/-! # One observable per lag at every large choice of amplitude -/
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

variable {G : Set ℝ}

theorem sample_level (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hp : 3 ≤ P) (he : P*(3+γ+ν₀) = 3)
    (hB : 1 ≤ B) :
    ∃ H > (0:ℝ), ∃ c > (0:ℝ), ∀ G, Covers G B → ∀ T > (0:ℝ), ¬ LocallyBounded u T →
      ∀ δ > (0:ℝ), ∀ N > (0:ℝ), ∀ᶠ X : ℝ in atTop, ∃ r ∈ G, r ∈ Ioo (0:ℝ) δ ∧
        let L := level H (index γ) (P*ν₀/3) X r
        N ≤ L ∧ c*X*L^(1-P) < tail L (u (T-r)) := by
  have hv := hb.exponent.1
  have hp' : 0 < P := by linarith
  have ha : 0 < BalanceTail.exponent γ P := by rw [CriticalWindow.exponent_eq he]; positivity
  obtain ⟨K,hk⟩ := BalanceTail.prices γ P (Fisher.information f) ha
  obtain ⟨d,hd,H,hH,hc',hD⟩ := widths ha hk.positive hB b
  have hd' : 0 < d := by linarith
  refine ⟨H,hH,(2*d)^(1-P)/2,by positivity,?_⟩
  intro G hg T ht hs δ hδ N hN
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp (hg.sample hH hδ)
  have hh := all_heights hl hb ht ((mean_criterion hl hb hc ht).not.mpr hs) hp he ha
    hk hH hd hc' hD (max 1 (2*d*N))
  filter_upwards [hh,eventually_gt_atTop 0,(tendsto_rpow_atTop (index_mem S.soft).1).eventually
    (eventually_ge_atTop R₀)] with X h hX hx
  obtain ⟨M,hM,hM',hm⟩ := h
  obtain ⟨hm₁,hm₂⟩ := max_le_iff.mp hM
  have hr₀ : R₀ ≤ frequency γ P X M :=
    hx.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hm₁ ha.le))
  obtain ⟨r,hr,hr',h₁,h₂⟩ := hR₀ _ hr₀
  obtain ⟨hz,hz'⟩ := Lasts.sampled hm h₁ h₂
  have h₃ := level_bounds hX hH ha hM' hd' hD (θ := index γ) h₁ h₂
  refine ⟨r,hr,hr',?_⟩
  rw [← CriticalWindow.exponent_eq he]
  exact ⟨le_of_mul_le_mul_left (hm₂.trans h₃.2.2) (by positivity : 0 < 2*d),
    one_level (hl.density _ hz) hX hd' hM' hp h₃ hz'⟩

end Critical
end LossWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
