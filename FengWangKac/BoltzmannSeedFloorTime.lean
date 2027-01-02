import FengWangKac.BoltzmannSeedFloorAngles

/-! # A uniform lifetime for the selected region across kinetic powers -/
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

open Fisher.Temporal
theorem time_bound (h₀ : VerySoft γ₀) (B : ℝ) (I : ℝ) :
    ∃ K > (0:ℝ), ∀ ⦃b : Angular⦄ ⦃l ν₀ γ Λ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      Bounds b B l ν₀ →
      γ ∈ Icc γ₀ (-2) → Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      LogSolution b γ u T c C a A L → Fisher.information (u 0) ≤ I →
      ∀ t ∈ Icc 0 T, velocityL1 (u t) (u 0) ≤ K*t := by
  let K := 2*cost γ₀ (UniformCrossing.cube I) I * B
  refine ⟨max 1 K,one_pos.trans_le (le_max_left _ _),?_⟩
  intro b l ν₀ γ Λ T c C a A L u hb' hγ hg hd hu hi t ht
  obtain ⟨_,_,_,_,hb,hν⟩ := hb'.power
  have hsoft : VerySoft γ := ⟨h₀.1.trans_le hγ.1,hγ.2⟩
  have h := Fisher.Temporal.lipschitz hu hb hν hsoft hg hd ht (left_mem_Icc.mpr hu.time)
  rw [sub_zero,abs_of_nonneg ht.1] at h
  refine h.trans (mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right _ _)) ht.1)
  have hI := Fisher.Weighted.information_nonnegative (u 0)
  have h₁ := cost_mono h₀ hsoft hγ.1 hI (Fisher.cubicCap (u 0))
  have h₂ := Fisher.regular_cubic hu hb hsoft hg hd (left_mem_Icc.mpr hu.time)
  have h₃ := Fisher.Temporal.kernel_nonneg hu.initial h₀ h₂
  have h₄ : cost γ₀ (Fisher.cubicCap (u 0)) (Fisher.information (u 0)) ≤
      cost γ₀ (UniformCrossing.cube I) I := by
    unfold Fisher.Temporal.cost
    refine mul_le_mul ?_ (by linarith) (by positivity) ?_
    · unfold Fisher.Temporal.kernel Relaxation.radialCost
      exact add_le_add le_rfl (Uniform.cubic_cap hi)
    unfold Fisher.Temporal.kernel Relaxation.radialCost at *
    exact h₃.trans (add_le_add le_rfl (Uniform.cubic_cap hi))
  have h₅ := (ClassicalUpgrade.firstMoment hb hν).nonneg
  have h₆ := (Fisher.Temporal.cost_nonneg hu.initial h₀ h₂ le_rfl).trans h₄
  unfold Fisher.Temporal.bound Fisher.Temporal.price K
  linarith only [mul_le_mul_of_nonneg_right (h₁.trans h₄) h₅,
    mul_le_mul_of_nonneg_left hb'.first h₆]

theorem persistent (h₀ : VerySoft γ₀) (B : ℝ) (hI : 0 < I) :
    ∃ R ≥ (1:ℝ), ∃ r ∈ Ioc (0:ℝ) 1, ∃ m ∈ Ioc (0:ℝ) 1, ∃ τ > (0:ℝ),
    ∀ ⦃b : Angular⦄ ⦃l ν₀ γ Λ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      Bounds b B l ν₀ →
      γ ∈ Icc γ₀ (-2) → Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      LogSolution b γ u T c C a A L → Fisher.information (u 0) ≤ I → moment 2 (u 0) ≤ I →
      ∃ y : Velocity, ‖y‖ ≤ R ∧ ∀ t ∈ Icc 0 T, t ≤ τ →
        (∫ v, deficit (u t) y r m v) ≤ π*m/48*r^3 := by
  obtain ⟨R,hR,r,hr,m,hm,h⟩ := choose hI
  obtain ⟨K,hK,h'⟩ := time_bound h₀ B I
  have hr' := hr.1
  have hm' := hm.1
  refine ⟨R,hR,r,hr,m,hm,π*m/96*r^3/K,by positivity,?_⟩
  intro b l ν₀ γ Λ T c C a A L u hb' hγ hg hd hu hi he
  obtain ⟨y,hy,hy'⟩ := h hu.initial hi he
  refine ⟨y,hy,fun t ht ht' => ?_⟩
  have ht₀ := (h' hb' hγ hg hd hu hi t ht).trans ((le_div_iff₀' hK).mp ht')
  refine (transfer (SharpCooling.density (hu.slice _ ht)) (SharpCooling.density hu.initial)
    y r m).trans ?_
  linarith only [hy',ht₀]

end Seed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
