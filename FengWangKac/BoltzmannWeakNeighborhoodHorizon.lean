import FengWangKac.BoltzmannWeakNeighborhoodEntry
import FengWangKac.BoltzmannHSUkHorizon

/-! # Reduction of global proximity to comparison on a finite interval -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.Neighborhood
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
variable {γ₁ γ₂ γ₃ C₄ a₅ B₄ L₄ A₄ H₃ H₄ e₃ D₂ d₃ τ₃ K₃ : ℝ}
variable {q₀ q₁ q₂ : ℝ → Velocity → ℝ}
open LongTime

theorem horizon (hq : Regular b γ₁ q₀) (hU : 0 < U)
    (hr : ∀ t ≥ 0, ∀ v, q₀ t v ≤ U) (ha : U^(P-1) ≤ X)
    (heq : Tendsto (fun t => velocityL1 (q₀ t) (equilibriumDensity (q₀ 0))) atTop (𝓝 0))
    (hb : PowerAngles b β ν₀ (π/2) l D) (R B K V₀ N₀ : ℝ) (n : ℕ)
    (hε : 0 < ε) (hv : ε ≤ V₀^(1-P)) :
    ∃ s > (0:ℝ), ∃ δ > (0:ℝ), ∀ ⦃γ T c C a A L : ℝ⦄ ⦃u₀ u : ℝ → Velocity → ℝ⦄
        ⦃f : Velocity → ℝ⦄ ⦃S : Scheme b γ f⦄ ⦃φ : ℕ → ℕ⦄,
        Guard b γ ν₀ l R B K P X V₀ N₀ n → S.Limit φ u →
        LogSolution b γ u₀ T c C a A L → u₀ 0 = f →
        Decay f P (X/2^P) → moment (2*(n+6)) f ≤ N₀ →
        (∀ t ∈ Icc 0 (min T s), velocityL1 (u₀ t) (q₀ t) ≤ δ) →
        ∀ t ∈ Icc 0 T, velocityL1 (u₀ t) (q₀ t) ≤ ε := by
  obtain ⟨_,_,_,_,_,hf⟩ := hq.slice le_rfl
  have hH := heat_pos hf
  obtain ⟨_,_,_,_,hg⟩ := thermal_stationary hH (bulk (q₀ 0))
  have hε' := half_pos hε
  obtain ⟨η,hη,hw⟩ := Late.entropy_window hg.density hg.bounds (cube P X) B
    (by positivity : 0 < (ε/2)^2/2)
  obtain ⟨s,hs⟩ := eventually_atTop.1 ((eventually_gt_atTop (0:ℝ)).and
    (heq.eventually (gt_mem_nhds (lt_min hε' (half_pos hη)))))
  have hs' := (hs s le_rfl).1
  refine ⟨s,hs',min ε (η/2),lt_min hε (half_pos hη),?_⟩
  intro γ T c C a A L u₀ u f S φ h hl hu hi h₁ h₂ hh t ht
  rcases le_total t s with he|he
  · exact (hh t ⟨ht.1,le_min ht.2 he⟩).trans (min_le_left _ _)
  have hτ : s ∈ Icc 0 T := ⟨hs'.le,he.trans ht.2⟩
  rw [min_eq_right hτ.2] at hh
  obtain ⟨h₃,h₄⟩ := entry h hl hb (restrict_solution hu hτ) hi h₁ h₂ hq hU hr ha
    (fun r hr' => (hh r hr').trans ((min_le_left _ _).trans hv))
  have hd : velocityL1 (u₀ s) (equilibriumDensity (q₀ 0)) ≤ η := by
    refine (Late.distance_add (hu.slice s hτ).density.integrable hg.density.integrable
      (hq.density hs'.le).integrable).trans ?_
    have hj := (hh s (right_mem_Icc.mpr hs'.le)).trans (min_le_right _ _)
    exact (add_le_add hj (lt_min_iff.mp (hs s le_rfl).2).2.le).trans_eq (add_halves η)
  have h₅ := hw (hu.slice s hτ).density (hu.slice s hτ).bounds h₃ h₄ hd
  have h₆ := Damping.remain_near hu hb.folded S.soft hH hε' hτ h₅ ⟨he,ht.2⟩
  exact (l1_triangle (hu.slice t ht).density.integrable (hq.density ht.1).integrable
    hg.density.integrable).trans ((add_le_add h₆
      (lt_min_iff.mp (hs t he).2).1.le).trans_eq (add_halves ε))

end BalanceTail.Neighborhood
end FengWangKac.Boltzmann.Continuation.Viscosity
