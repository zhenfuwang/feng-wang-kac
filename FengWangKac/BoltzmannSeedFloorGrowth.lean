import FengWangKac.BoltzmannSeedFloorRamp

/-! # A uniform increase of radius by a factor five fourths after any positive delay -/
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

def Disk (u : ℝ → Velocity → ℝ) (y : Velocity) (s T R m : ℝ) :=
  ∀ t ∈ Icc s T, ∀ v, ‖v-y‖ ≤ R → m ≤ u t v

theorem margin (hR : 0 < R) (hv : ‖v-y‖ ≤ 5/4*R) :
    (1:ℝ)/16 ≤ Spread.cap (4/3*R) (v-y) := by
  refine le_trans ?_ (le_max_left _ _)
  rw [le_sub_comm,div_le_iff₀ (by positivity)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans (by nlinarith [sq_nonneg R])

theorem raise (hl : 0 < l) (ν₀ : ℝ) (hB : 0 < B) (hK : 1 ≤ K)
    (hR : 0 < R) (hδ : 0 < δ) (hη : η ∈ Ioc (0:ℝ) (1/4)) (hr : 0 < r)
    (hm : 0 < m) :
    ∃ m' > (0:ℝ), ∀ ⦃b : Angular⦄ ⦃γ T c C a A L s : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄ ⦃y : Velocity⦄,
      Bounds b B l ν₀ → LogSolution b γ u T c C a A L → VerySoft γ →
      (∀ t ∈ Icc (0:ℝ) T, CapMass.Growth (u t) 0 K 2) → 0 ≤ s →
      (∀ x ∈ Icc s T, ∀ w, ‖w-y‖ < 4/3*R → ∀ d ∈ Icc 0 (m/4), Gain γ (u x) w d η r) →
        Disk u y (s+δ) T (5/4*R) m' := by
  have h₁ := angularDensity_pos hl ν₀
  have h₂ := one_pos.trans_le (curvature_one (4/3*R))
  have h₃ := charge_pos hB hK
  have h₄ := hη.1
  let U := 1/δ + charge B K * curvature (4/3*R)
  have hU : 0 < U := by unfold U; positivity
  let H := min (m/4/curvature (4/3*R)) (angularDensity l ν₀*η*r/8/U)
  have hH : 0 < H := by unfold H; positivity
  have hsmall : H * curvature (4/3*R) ≤ m/4 := (le_div_iff₀ h₂).mp (min_le_left _ _)
  have hcost : H/δ + charge B K*(H*curvature (4/3*R)) < angularDensity l ν₀*η*r/4 := by
    have h : H*U ≤ angularDensity l ν₀*η*r/8 := (le_div_iff₀ hU).mp (min_le_right _ _)
    unfold U at h
    rw [mul_add,mul_one_div] at h
    linarith only [h,show 0 < angularDensity l ν₀*η*r by positivity]
  refine ⟨H*(1/16),by positivity,?_⟩
  intro b γ T c C a A L s u y hb hu hγ hG hs hg t ht v hv
  exact (mul_le_mul_of_nonneg_left (margin hR hv) hH.le).trans
    (Seed.ramp hu hb hγ hG hK hs (by positivity) hH.le hδ hη.1 hη.2 hr.le hcost
      (fun x hx w hw d hd => hg x hx w hw d ⟨hd.1,hd.2.trans hsmall⟩) ht v)

end Seed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
