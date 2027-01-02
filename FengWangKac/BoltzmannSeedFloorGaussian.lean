import FengWangKac.BoltzmannSeedFloorExpansion

/-! # A common Gaussian lower bound after any positive delay, uniform in the kinetic power -/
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

theorem create (hl : 0 < l) (ν₀ : ℝ) (hB : 0 < B) (hK : 1 ≤ K)
    (hδ : δ ∈ Ioc (0:ℝ) 1) (hm : m ∈ Ioc (0:ℝ) 1) :
    ∃ c₀ > (0:ℝ), ∃ A₀ > (0:ℝ),
      ∀ ⦃b : Angular⦄ ⦃γ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
        Bounds b B l ν₀ → VerySoft γ → LogSolution b γ u T c C a A L →
        (∀ t ∈ Icc (0:ℝ) T, CapMass.Growth (u t) 0 K 2) →
        CoreOn u 0 T 1 m → ∀ t ∈ Icc (δ/16) T, ∀ v, bell c₀ A₀ v ≤ u t v := by
  have hδ' := hδ.1
  have ha := angularDensity_pos hl ν₀
  have hb' := Spread.boost_pos
  obtain ⟨Y,hY,hy⟩ := small_slope (by have := charge_pos hB hK; positivity : 0 ≤ 2*charge B K)
    (show 0 < angularDensity l ν₀*δ*Spread.boost/80 by positivity)
    (show (0:ℝ) < 1/8 by norm_num)
  have hY' : Y ∈ Ioc (0:ℝ) (1/4) := ⟨hY.1,by linarith [hY.2]⟩
  obtain ⟨C,hC,h⟩ := height_lower hY' hm
  refine ⟨exp (-C),by positivity,8*C,by positivity,?_⟩
  intro b γ T c C' a A L u hb hγ hu hG hi t ht v
  have h₁ (j : ℕ) : 0 ≤ Spread.start 0 j := by
    unfold Spread.start
    linarith only [(Spread.width_mem j).2]
  have h₂ (j : ℕ) : CoreOn u (δ*Spread.start 0 j) T (Spread.radius j) (height Y m j) := by
    induction j with
    | zero =>
      rw [show Spread.start 0 0 = 0 by unfold Spread.start Spread.width; norm_num,mul_zero]
      exact hi
    | succ j ih =>
      rw [Spread.start_succ,mul_add]
      exact Seed.expand hu hb hB hγ hG hK hδ hY hy (mul_nonneg hδ'.le (h₁ j))
        (radius_one j) (height_mem hY' hm j) (Spread.width_mem j) ih
  obtain ⟨j,hv,hj⟩ := Spread.cover v
  have h₃ : δ*Spread.start 0 j ≤ t := by
    refine le_trans ?_ ht.1
    unfold Spread.start
    linarith only [mul_pos hδ' (Spread.width_mem j).1]
  refine le_trans ?_ ((h j).trans (h₂ j t ⟨h₃,ht.2⟩ v hv))
  rw [bell,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hj hC.le]

theorem uniform (h₀ : VerySoft γ₀) (hl : 0 < l) (ν₀ : ℝ) (hB : 0 < B)
    (hI : 0 < I) (hδ : 0 < δ) :
    ∃ c₀ > (0:ℝ), ∃ A₀ > (0:ℝ),
    ∀ ⦃b : Angular⦄ ⦃γ Λ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      Bounds b B l ν₀ → γ ∈ Icc γ₀ (-2) → Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      LogSolution b γ u T c C a A L → Fisher.information (u 0) ≤ I → moment 2 (u 0) ≤ I →
      ∀ t ∈ Icc δ T, ∀ v, bell c₀ A₀ v ≤ u t v := by
  obtain ⟨m,hm,h⟩ := after h₀ hl ν₀ hB hI (half_pos hδ) 1
  obtain ⟨c₀,hc,A₀,ha,h'⟩ := Seed.create hl ν₀ hB
    (show 1 ≤ capCost I from le_max_left _ _)
    (show min δ 1 ∈ Ioc (0:ℝ) 1 from ⟨lt_min hδ one_pos,min_le_right _ _⟩)
    (show min m 1 ∈ Ioc (0:ℝ) 1 from ⟨lt_min hm one_pos,min_le_right _ _⟩)
  refine ⟨c₀,hc,A₀,ha,?_⟩
  intro b γ Λ T c C a A L u hb' hγ hg hs hu hi he t ht v
  obtain ⟨_,_,_,_,hb,_⟩ := hb'.power
  have hsoft : VerySoft γ := ⟨h₀.1.trans_le hγ.1,hγ.2⟩
  have ht' : δ/2 ∈ Icc (0:ℝ) T := ⟨by positivity,by linarith [ht.1,ht.2]⟩
  have h₀ := shifted_log hu ht'
  have h₁ := h hb' hγ hg hs hu hi he
  have h₂ := h' hb' hsoft h₀ (fun r hr =>
    common_growth hb hsoft hg hs hu hi _ (Icc_subset_Icc ht'.1 le_rfl (add_time hr)))
    (fun r hr v hv => (min_le_left _ _).trans (h₁ _ (add_time hr) v hv))
    (t-δ/2) ⟨by linarith [min_le_left δ 1,ht.1],sub_le_sub ht.2 le_rfl⟩ v
  simpa [translateTime] using h₂

theorem gaussian (h₀ : VerySoft γ₀) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (hI : 0 < I) (hδ : 0 < δ) :
    ∃ c₀ > (0:ℝ), ∃ A₀ > (0:ℝ),
    ∀ ⦃γ Λ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      γ ∈ Icc γ₀ (-2) → Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      LogSolution b γ u T c C a A L → Fisher.information (u 0) ≤ I → moment 2 (u 0) ≤ I →
      ∀ t ∈ Icc δ T, ∀ v, bell c₀ A₀ v ≤ u t v := by
  obtain ⟨c,hc,A,ha,h⟩ := uniform h₀ hb.lower_pos ν₀ (budget_pos b) hI hδ
  exact ⟨c,hc,A,ha,fun _ _ _ _ _ _ _ _ _ => h (bounds hb hν)⟩

end Seed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
