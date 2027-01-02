import FengWangKac.BoltzmannEntropyCompactL1
import FengWangKac.BoltzmannSeedFloorChoice

/-! # A common ball with small density deficit at bounded entropy production -/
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
namespace EntropyCompact
open Relaxation
open scoped ComplexConjugate
variable {μ ρ' μ' : Measure Velocity} {ζ ξ' ξ₁ : Velocity} {b' : Angular} {E₁ E₂ J₁ : ℝ}

open Seed

theorem seed (hb : PowerAngles b β ν₀ (π/2) l D) (K : ℝ) (hJ : 0 < J) (hM : 0 < M) :
    ∃ R ≥ (1:ℝ), ∃ r ∈ Ioc (0:ℝ) 1, ∃ m ∈ Ioc (0:ℝ) 1,
      ∀ ⦃f : Velocity → ℝ⦄ ⦃γ c C a A L : ℝ⦄, LogSlice f c C a A L →
        VerySoft γ → (∀ v, f v ≤ M) → moment 4 f ≤ J → dissipationRate b γ f ≤ K →
        ∃ y : Velocity, ‖y‖ ≤ R ∧ (∫ v, Seed.deficit f y r m v) ≤ π*m/96*r^3 := by
  let R := 1+2*J
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨ε,hε,ha⟩ := choose_length (8*(π*4/3*3^3)) (by positivity : 0 < π/192)
  obtain ⟨ρ,hρ,ht⟩ := EntropyCompact.translation hb J K hM hε
  let r := min 1 (ρ/3)
  have hr : r ∈ Ioc (0:ℝ) 1 := ⟨by unfold r; positivity,min_le_left _ _⟩
  let m := min 1 (1/8/(π*4/3*R^3*2))
  have hm : m ∈ Ioc (0:ℝ) 1 := ⟨by unfold m; positivity,min_le_left _ _⟩
  refine ⟨R,by unfold R; linarith,r,hr,m,hm,?_⟩
  intro f γ c C a A L hf hγ hu hj hk
  have hc := central hf hR (by unfold R; linarith only [moment_le hf (by decide : 0 < 2) (by decide : 2 ≤ 4) hj])
  have hd := SharpCooling.density hf
  have hm' : m ≤ 1/8/(π*4/3*R^3*2) := min_le_right _ _
  rw [le_div_iff₀' (by positivity)] at hm'
  have hδ : 3*r ≤ ρ := by linarith only [show r ≤ ρ/3 from min_le_right _ _]
  obtain ⟨y,hy,hy',hh⟩ := center_local hd hR hm.1 hr.1 hc (by linarith only [hm'])
    (fun z hz => ht hf hγ hu hj hk z (hz.trans hδ)) (by positivity) ha
  exact ⟨y,hy,Seed.relative hd hm.1 hy' hh⟩

end EntropyCompact
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
