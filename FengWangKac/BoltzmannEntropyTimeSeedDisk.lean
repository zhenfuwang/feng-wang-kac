import FengWangKac.BoltzmannEntropyTimeSeedWindow

/-! # Creating a positive disk after an entropy production slice -/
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
namespace EntropySeed
open Relaxation EntropyCompact Comparison
open Appendix.ClassicalUpgrade Fluctuation
open scoped ComplexConjugate
variable {μ ρ' μ' : Measure Velocity} {ζ ξ' ξ₁ : Velocity} {b' : Angular} {E₁ E₂ J₁ : ℝ}

theorem early (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1)
    (K : ℝ) (hJ : 0 < J) (hM : 0 < M) (hδ : 0 < δ) :
    ∃ τ ∈ Ioc (0:ℝ) δ, ∃ c₀ > (0:ℝ),
      ∀ ⦃γ c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      LogSolution b γ u τ c C a A L → VerySoft γ → Control u τ M J →
      dissipationRate b γ (u 0) ≤ K → ∀ v, ‖v‖ ≤ 16 → c₀ ≤ u τ v := by
  obtain ⟨R,hR,r,hr,m,hm,T,hT,h⟩ := persistent hb hν K hJ hM
  let τ := min T δ
  have ht : 0 < τ := lt_min hT hδ
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((16+R)/r) (by norm_num : (1:ℝ) < 5/4)
  have hd : 0 < τ/(n+1:ℝ) := by positivity
  obtain ⟨c₀,hc,h'⟩ := Seed.iterate hb.lower_pos ν₀ (Seed.budget_pos b) (growth_one M)
    hr hm.1 hd n
  refine ⟨τ,⟨ht,min_le_right _ _⟩,c₀,hc,?_⟩
  intro γ c C a A L u hu hγ hU hk v hv
  obtain ⟨y,hy,hz⟩ := h hu hγ hU.peak hU.fourth hk
  have h₁ := h' (Seed.bounds hb hν) hu hγ (hU.growth hu)
    (fun t h₁ => hz t h₁ (h₁.2.trans (min_le_left _ _)))
  rw [mul_div_cancel₀ _ (by positivity : (n+1:ℝ) ≠ 0)] at h₁
  exact h₁ τ ⟨le_rfl,le_rfl⟩ v ((norm_sub_le _ _).trans
    ((add_le_add hv hy).trans ((div_lt_iff₀ hr.1).mp hn).le))

theorem disk (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1)
    (hJ : 0 < J) (hM : 0 < M) (hδ : 0 < δ) :
    ∃ c₀ > (0:ℝ), ∀ ⦃γ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      LogSolution b γ u T c C a A L → VerySoft γ → Control u T M J → δ ≤ T →
      ∃ s ∈ Icc (0:ℝ) δ, ∀ v, ‖v‖ ≤ 16 → c₀ ≤ u s v := by
  let K := (M+2*rootPrice J+1)/(δ/2)
  obtain ⟨τ,hτ,c₀,hc,h⟩ := early hb hν K hJ hM (half_pos hδ)
  refine ⟨c₀,hc,?_⟩
  intro γ T c C a A L u hu hγ hU ht
  have ht' : δ/2 ≤ T := by linarith
  obtain ⟨s,hs,hk⟩ := EntropySeed.select hu hb.folded hγ (half_pos hδ) ht'
    (hU.peak _ (left_mem_Icc.mpr hu.time)) (hU.fourth _ ⟨(half_pos hδ).le,ht'⟩)
  have hs' : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans ht'⟩
  have hd : τ ∈ Icc 0 (T-s) := ⟨hτ.1.le,by linarith [hs.2,hτ.2]⟩
  refine ⟨s+τ,⟨add_nonneg hs.1 hτ.1.le,by linarith [hs.2,hτ.2]⟩,?_⟩
  exact h (restrict_solution (shifted_log hu hs') hd) hγ ((hU.shift hs').restrict hd.2)
    (by simpa only [translateTime,add_zero] using hk)

end EntropySeed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
