import FengWangKac.BoltzmannMorreyDataBootstrap
import FengWangKac.BoltzmannCapMassSingular
import FengWangKac.BoltzmannTerminalAlternative

/-! # Exclusion of the terminal concentration by left continuity of each cap -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
open LocalMass.Interior
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}

variable {π₁ : Powers κ ν₀ j}
namespace MorreyData
open Frozen.Portion
open Relaxation
variable {N₀ N₁ X₂ C₂ M₀ M₁ B₁ a₁ c₁ L₁ H₁ T₁ U₁ V₁ Z₀ : ℝ} {u₀ : ℝ → Velocity → ℝ} {k k₁ k₂ : ℕ}
open Partial Partial.Smoothing

theorem close (hl : S.Limit φ u) (hT : 0 < T)
    (h : ∀ t ∈ Ioo (0:ℝ) T, Growth (u t) 0 X j) : Growth (u T) 0 X j := by
  intro r hr _ hu
  have hc := (path_lip hl hr hu).continuousOn.continuousAt (Ici_mem_nhds hT)
  have ht : Tendsto (path u r) (𝓝[<] T) (𝓝 (path u r T)) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT hT] with t ht'
  exact h t ht' r hr hr.le hu

theorem Stable.solvable (h : Stable b γ j τ W N₀ X η M w n)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (hf : Datum f C a L)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hκ : 2 ≤ -(γ+ν₀)) (hj : -(γ+ν₀) < j)
    (hi : Growth f 0 W j) (hN : moment (2*(n+6)) f ≤ N₀)
    (hv : velocityEntropy f (thermal τ w) ≤ η) :
    ∀ T > (0:ℝ), Solvable b γ f T := by
  rcases Terminal.lifespan hf hb S.soft with h₀|⟨s,hs⟩
  · exact h₀
  exfalso
  refine no_power hl hf hb hg hd rfl hκ hs hj X (close hl hs.1 ?_)
  intro t ht
  obtain ⟨q,_,_,_,_,_,h₀,hq⟩ := (hs.2 t ht.1).mpr ht.2
  exact (h hl hq h₀ hi hN hv t (right_mem_Icc.mpr ht.1.le)).1

end MorreyData
end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
