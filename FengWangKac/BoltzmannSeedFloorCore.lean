import FengWangKac.BoltzmannSeedFloorIteration
import FengWangKac.BoltzmannSeedFloorQuadratic

/-! # A uniform positive core after any delay from energy and Fisher information -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialFloor
open Fisher.LocalCap
open Sharp.Rosenthal Spread Decay Partial Appendix.Regularized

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

variable {X₁ ν₁ Y₁ D₁ : ℝ}
namespace Seed
open Relaxation

theorem early (h₀ : VerySoft γ₀) (hl : 0 < l) (ν₀ : ℝ) (hB : 0 < B)
    (hI : 0 < I) (hδ : 0 < δ) (Y : ℝ) :
    ∃ τ ∈ Ioc (0:ℝ) δ, ∃ c₀ > (0:ℝ),
    ∀ ⦃b : Angular⦄ ⦃γ Λ c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      Bounds b B l ν₀ → γ ∈ Icc γ₀ (-2) → Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      LogSolution b γ u τ c C a A L → Fisher.information (u 0) ≤ I → moment 2 (u 0) ≤ I →
      ∀ v, ‖v‖ ≤ Y → c₀ ≤ u τ v := by
  obtain ⟨R,hR,r,hr,m,hm,T,hT,h⟩ := persistent h₀ B hI
  let τ := min T δ
  have ht : 0 < τ := lt_min hT hδ
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((Y+R)/r) (by norm_num : (1:ℝ) < 5/4)
  have hd : 0 < τ/(n+1:ℝ) := by positivity
  obtain ⟨c₀,hc,h'⟩ := iterate hl ν₀ hB (show 1 ≤ capCost I from le_max_left _ _) hr hm.1 hd n
  refine ⟨τ,⟨ht,min_le_right _ _⟩,c₀,hc,?_⟩
  intro b γ Λ c C a A L u hb' hγ hg hsq hu hi he v hv
  obtain ⟨_,_,_,_,hb,_⟩ := hb'.power
  have hsoft : VerySoft γ := ⟨h₀.1.trans_le hγ.1,hγ.2⟩
  obtain ⟨y,hy,hz⟩ := h hb' hγ hg hsq hu hi he
  have h₁ := h' hb' hu hsoft (common_growth hb hsoft hg hsq hu hi)
    (fun t h₁ => hz t h₁ (h₁.2.trans (min_le_left _ _)))
  rw [mul_div_cancel₀ _ (by positivity : (n+1:ℝ) ≠ 0)] at h₁
  exact h₁ τ ⟨le_rfl,le_rfl⟩ v ((norm_sub_le _ _).trans
    ((add_le_add hv hy).trans ((div_lt_iff₀ hr.1).mp hn).le))

theorem after (h₀ : VerySoft γ₀) (hl : 0 < l) (ν₀ : ℝ) (hB : 0 < B)
    (hI : 0 < I) (hδ : 0 < δ) (Y : ℝ) :
    ∃ c₀ > (0:ℝ),
    ∀ ⦃b : Angular⦄ ⦃γ Λ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      Bounds b B l ν₀ → γ ∈ Icc γ₀ (-2) → Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      LogSolution b γ u T c C a A L → Fisher.information (u 0) ≤ I → moment 2 (u 0) ≤ I →
      CoreOn u δ T Y c₀ := by
  obtain ⟨τ,hτ,c₀,hc,h⟩ := early h₀ hl ν₀ hB hI hδ Y
  refine ⟨c₀,hc,?_⟩
  intro b γ Λ T c C a A L u hb' hγ hg hsq hu hi he t ht v hv
  obtain ⟨_,_,_,_,hb,_⟩ := hb'.power
  have hsoft : VerySoft γ := ⟨h₀.1.trans_le hγ.1,hγ.2⟩
  have ha : t-τ ∈ Icc 0 T := ⟨sub_nonneg.mpr (hτ.2.trans ht.1),
    (sub_le_self _ hτ.1.le).trans ht.2⟩
  have h' := shifted_log hu ha
  have hh := restrict_solution h' (show τ ∈ Icc (0:ℝ) (T-(t-τ)) from ⟨hτ.1.le,by linarith [ht.2]⟩)
  have hi' := (Fisher.regular_antitone hu hb hsoft hg hsq (left_mem_Icc.mpr hu.time) ha ha.1).trans hi
  have he' := (energy_conserved (hu.slice _ ha) hu.initial
    (LongTime.moments hu hb.folded hsoft ha)).le.trans he
  have h₁ := h hb' hγ hg hsq hh (by simpa [translateTime] using hi') (by simpa [translateTime] using he') v hv
  simpa [translateTime] using h₁

end Seed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
