import FengWangKac.BoltzmannWeakNeighborhoodHorizon
import FengWangKac.BoltzmannLogMorreyPressure

/-! # Reducing uniform stability to a single positive-time entropy comparison -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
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
namespace CriticalStability
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open Partial Partial.Smoothing
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}

theorem horizon (hq : LongTime.Regular b γ₁ q₀)
    (heq : Tendsto (fun t => velocityL1 (q₀ t) (equilibriumDensity (q₀ 0))) atTop (𝓝 0))
    (hb : PowerAngles b β ν₀ (π/2) l D) (K M : ℝ) (hε : 0 < ε) :
    ∃ s ≥ (1:ℝ), ∃ δ > (0:ℝ), ∀ ⦃γ T c C a A L : ℝ⦄ ⦃q₁ : ℝ → Velocity → ℝ⦄,
      VerySoft γ → LogSolution b γ q₁ T c C a A L →
      (∀ t ∈ Icc 0 (min T s), velocityL1 (q₁ t) (q₀ t) ≤ δ) →
      (s ∈ Icc 0 T → Expected volume (fun v => q₁ s v^3) K ∧
        Expected volume (Relaxation.weight 4 (q₁ s)) M) →
      ∀ t ∈ Icc 0 T, velocityL1 (q₁ t) (q₀ t) ≤ ε := by
  obtain ⟨_,_,_,_,_,hf⟩ := hq.slice le_rfl
  have hH := heat_pos hf
  obtain ⟨_,_,_,_,hg⟩ := thermal_stationary hH (bulk (q₀ 0))
  have hε' := half_pos hε
  obtain ⟨η,hη,hw⟩ := Late.entropy_window hg.density hg.bounds K M
    (by positivity : 0 < (ε/2)^2/2)
  obtain ⟨s,hs⟩ := eventually_atTop.1 ((eventually_ge_atTop (1:ℝ)).and
    (heq.eventually (gt_mem_nhds (lt_min hε' (half_pos hη)))))
  have hs' := zero_lt_one.trans_le (hs s le_rfl).1
  refine ⟨s,(hs s le_rfl).1,min ε (η/2),lt_min hε (half_pos hη),?_⟩
  intro γ T c C a A L q₁ hγ hu hh hx t ht
  rcases le_total t s with he|he
  · exact (hh t ⟨ht.1,le_min ht.2 he⟩).trans (min_le_left _ _)
  have hτ : s ∈ Icc 0 T := ⟨hs'.le,he.trans ht.2⟩
  rw [min_eq_right hτ.2] at hh
  obtain ⟨h₃,h₄⟩ := hx hτ
  have hd : velocityL1 (q₁ s) (equilibriumDensity (q₀ 0)) ≤ η := by
    refine (Late.distance_add (hu.slice s hτ).density.integrable hg.density.integrable
      (hq.density hs'.le).integrable).trans ?_
    have hj := (hh s (right_mem_Icc.mpr hs'.le)).trans (min_le_right _ _)
    exact (add_le_add hj (lt_min_iff.mp (hs s le_rfl).2).2.le).trans_eq (add_halves η)
  have h₅ := hw (hu.slice s hτ).density (hu.slice s hτ).bounds h₃ h₄ hd
  have h₆ := Damping.remain_near hu hb.folded hγ hH hε' hτ h₅ ⟨he,ht.2⟩
  exact (l1_triangle (hu.slice t ht).density.integrable (hq.density ht.1).integrable
    hg.density.integrable).trans ((add_le_add h₆
      (lt_min_iff.mp (hs t he).2).1.le).trans_eq (add_halves ε))

end CriticalStability
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
