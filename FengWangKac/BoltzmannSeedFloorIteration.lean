import FengWangKac.BoltzmannSeedFloorGrowth
import FengWangKac.BoltzmannSeedFloorTime

/-! # Finite expansion from an approximately positive ball to a prescribed compact region -/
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

theorem iterate (hl : 0 < l) (ν₀ : ℝ) (hB : 0 < B) (hK : 1 ≤ K)
    (hr : r ∈ Ioc (0:ℝ) 1) (hm : 0 < m) (hδ : 0 < δ) (n : ℕ) :
    ∃ m' > (0:ℝ), ∀ ⦃b : Angular⦄ ⦃γ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄ ⦃y : Velocity⦄,
      Bounds b B l ν₀ → LogSolution b γ u T c C a A L → VerySoft γ →
      (∀ t ∈ Icc (0:ℝ) T, CapMass.Growth (u t) 0 K 2) →
      (∀ t ∈ Icc (0:ℝ) T, (∫ v, deficit (u t) y r m v) ≤ π*m/48*r^3) →
      Disk u y ((n+1:ℝ)*δ) T ((5/4)^n*r) m' := by
  have hr' := hr.1
  induction n with
  | zero =>
    obtain ⟨a,ha,h⟩ := raise hl ν₀ hB hK hr' hδ (show (1:ℝ)/4 ∈ Ioc 0 (1/4) by constructor <;> norm_num)
      (by positivity : 0 < π*m^2/3*r^3) hm
    refine ⟨a,ha,?_⟩
    intro b γ T c C a A L u y hb hu hγ hG he
    have hj := h (y := y) hb hu hγ hG (le_refl (0:ℝ)) (fun t ht v hv d hd =>
      gain (y := y) (hu.slice _ ht) hγ hm hr (by linarith) hd.1 hd.2 (he t ht))
    simp only [Nat.cast_zero,zero_add,one_mul,pow_zero] at hj ⊢
    exact fun t ht v hv => hj t ht v (by linarith)
  | succ n ih =>
    obtain ⟨a,ha,hi⟩ := ih
    let R := (5/4)^n*r
    have hR : 0 < R := by unfold R; positivity
    have he : 4/3*R ≤ Spread.outer (1/32) R := by
      apply mul_le_mul_of_nonneg_right _ hR.le
      have h₁ : 7/5 ≤ √2 := by norm_num [Real.le_sqrt]
      linarith
    obtain ⟨a',ha',h⟩ := raise hl ν₀ hB hK hR hδ
      (show (1:ℝ)/32/20 ∈ Ioc 0 (1/4) by constructor <;> norm_num)
      (return_pos hR ha (by norm_num : 0 < (1:ℝ)/32)) ha
    refine ⟨a',ha',?_⟩
    intro b γ T c C a A L u y hb hu hγ hG hdef
    have h₀ := hi hb hu hγ hG hdef
    have hs : 0 ≤ (n+1:ℝ)*δ := by positivity
    rw [Nat.cast_succ,add_mul _ 1,one_mul,pow_succ',mul_assoc]
    refine h hb hu hγ hG hs ?_
    intro t ht v hv d hd
    exact return_gain (Spread.background (hu.slice _ ⟨hs.trans ht.1,ht.2⟩)) hγ ha.le (h₀ t ht)
      hR (by norm_num) le_rfl (hv.le.trans he) hd.1 hd.2

end Seed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
