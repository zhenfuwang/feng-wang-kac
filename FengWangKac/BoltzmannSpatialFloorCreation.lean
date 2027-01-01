import FengWangKac.BoltzmannSpatialFloorExpansion

/-! # Gaussian positivity after any positive delay from a local core and quadratic growth -/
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

theorem create (hb : PowerAngles b β ν₀ (π/2) l D) (hK : 1 ≤ K)
    (hδ : δ ∈ Ioc (0:ℝ) 1) (hm : m ∈ Ioc (0:ℝ) 1) :
    ∃ c₀ > (0:ℝ), ∃ A₀ > (0:ℝ),
      ∀ ⦃γ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
        VerySoft γ → LogSolution b γ u T c C a A L →
        (∀ t ∈ Icc (0:ℝ) T, CapMass.Growth (u t) 0 K 2) →
        CoreOn u 0 T 1 m → ∀ t ∈ Icc (δ/16) T, ∀ v, bell c₀ A₀ v ≤ u t v := by
  have hδ' := hδ.1
  have ha := angularDensity_pos hb.lower_pos ν₀
  have hb' := Spread.boost_pos
  obtain ⟨Y,hY,hy⟩ := small_slope (fee_pos b hK).le
    (show 0 < angularDensity l ν₀*δ*Spread.boost/80 by positivity)
    (show (0:ℝ) < 1/4 by norm_num)
  obtain ⟨C,hC,h⟩ := height_lower hY hm
  refine ⟨exp (-C),by positivity,8*C,by positivity,?_⟩
  intro γ T c C' a A L u hγ hu hG hi t ht v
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
      exact expand hu hb hγ hG hK hδ hY hy (mul_nonneg hδ'.le (h₁ j))
        (radius_one j) (height_mem hY hm j) (Spread.width_mem j) ih
  obtain ⟨j,hv,hj⟩ := Spread.cover v
  have h₃ : δ*Spread.start 0 j ≤ t := by
    refine le_trans ?_ ht.1
    unfold Spread.start
    linarith only [mul_pos hδ' (Spread.width_mem j).1]
  refine le_trans ?_ ((h j).trans (h₂ j t ⟨h₃,ht.2⟩ v hv))
  rw [bell,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hj hC.le]

end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
