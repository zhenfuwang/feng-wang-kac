import FengWangKac.BoltzmannFreeDataFloor
import FengWangKac.BoltzmannFisherCreationWeighted

/-! # Creation of polynomial information from cubic control and a delayed height bound -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.Cooling.UniformData
open ThermalTail
open HighTail (index index_mem)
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
open Relaxation
variable {u₀ : ℝ → Velocity → ℝ} {a₃ C₃ a₄ B₀ B₁ M₀ M₁ T₂ L₂ U₁ χ₀ : ℝ}
open Partial.SharpPeak
variable {m₂ j₀ n₀ n₁ : ℕ} {u₁ : ℝ → Velocity → ℝ}
variable {d₃ d₄ d₅ r₁ r₂ τ₃ t₃ V₁ V₂ : ℝ}
variable {γ₂ γ₃ I₀ J₀ J₁ M₂ c₃ d₆ : ℝ} {j₁ m₃ i₀ i₁ : ℕ}
open Neighborhood (power_mono prices_common rate_uniform)
open Fisher.PowerWeight

theorem create_late (h₀ : VerySoft γ₀) (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1)
    (j : ℕ) :
    ∃ n : ℕ, ∀ T ∈ Ioc (0:ℝ) 1, ∀ M > (0:ℝ), ∀ B N : ℝ, ∃ I > (0:ℝ),
      ∀ ⦃γ Λ c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
        γ ∈ Icc γ₀ (-2) → Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
        LogSolution b γ u T c C a A L → moment (2*(n+6)) (u 0) ≤ N →
        (∀ t ∈ Icc 0 T, Expected volume (fun v => u t v^3) B) →
        (∀ t ∈ Icc (T/4) T, ∀ v, u t v ≤ M) →
        info j (u T) ≤ I ∧ moment (2*(j+6)) (u T) ≤ I := by
  obtain ⟨i,_,hw⟩ := FisherCreation.weighted h₀ hb hν j
  let n := max i j
  refine ⟨n,fun T hT M hM B N => ?_⟩
  have ht := hT.1
  obtain ⟨J,hJ,hj⟩ := uniform_moment h₀ n B N
  obtain ⟨c₀,hc,A₀,ha,h⟩ := floor_late hb hν ht hM hJ
  obtain ⟨I,hI,hi⟩ := hw c₀ A₀ J hc ha hJ (T/2) (half_pos ht)
  refine ⟨max I J,hI.trans_le (le_max_left _ _),?_⟩
  intro γ Λ c C a A L u hγ hg hd hu hn h₃ hu'
  have hsoft : VerySoft γ := ⟨h₀.1.trans_le hγ.1,hγ.2⟩
  have hm := hj hb.folded hγ hu hn h₃
  have hf := h hsoft hu hu' (fun t ht => hm t ht 4 (by omega))
  have hs : T/2 ∈ Icc (0:ℝ) T := ⟨by positivity,by linarith⟩
  have h₁ := hi hγ hg hd (shifted_log hu hs) (by linarith [hT.2])
    (fun _ hr => hf _ (add_time hr))
    (fun _ hr => hm _ (Icc_subset_Icc hs.1 le_rfl (add_time hr)) i (by unfold n; omega))
    (by linarith)
  refine ⟨le_trans ?_ (le_max_left _ _),(hm T (right_mem_Icc.mpr ht.le)
    (2*(j+6)) (by unfold n; omega)).trans (le_max_right _ _)⟩
  simpa only [translateTime,add_sub_cancel] using h₁

end BalanceTail.Cooling.UniformData
end FengWangKac.Boltzmann.Continuation.Viscosity
