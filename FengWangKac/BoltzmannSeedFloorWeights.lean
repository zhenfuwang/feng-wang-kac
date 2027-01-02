import FengWangKac.BoltzmannSeedFloorGaussian

/-! # A common polynomial Fisher bound after any delay with no shared initial lower envelope -/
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

open Fisher.PowerWeight

theorem weights (h₀ : VerySoft γ₀) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (j : ℕ) :
    ∃ n : ℕ, ∀ I > (0:ℝ), ∀ δ > (0:ℝ), ∀ N : ℝ, ∃ P > (0:ℝ),
      ∀ ⦃γ Λ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      γ ∈ Icc γ₀ (-2) → Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      LogSolution b γ u T c C a A L → Fisher.information (u 0) ≤ I → moment 2 (u 0) ≤ I →
      moment (2*(n+6)) (u 0) ≤ N →
      ∀ t ∈ Icc δ T, info j (u t) ≤ P := by
  obtain ⟨n,_,hn⟩ := FisherCreation.weighted h₀ hb hν j
  refine ⟨n,fun I hI δ hδ N => ?_⟩
  obtain ⟨B,hB,hj⟩ := Uniform.moments hb h₀ n I N
  obtain ⟨c₀,hc,A₀,ha,h⟩ := gaussian h₀ hb hν hI (half_pos hδ)
  let d := min (δ/2) 1
  have hd : 0 < d := lt_min (half_pos hδ) one_pos
  obtain ⟨P,hP,hp⟩ := hn c₀ A₀ B hc ha hB d hd
  refine ⟨P,hP,?_⟩
  intro γ Λ T c C a A L u hγ hg hs hu hi he hm t ht
  have hs₀ : δ/2 ≤ t-d := by unfold d; linarith only [min_le_left (δ/2) 1,ht.1]
  have hst : t-d ∈ Icc 0 T := ⟨(half_pos hδ).le.trans hs₀,(sub_le_self _ hd.le).trans ht.2⟩
  have hlate := shifted_log hu hst
  have hd' : d ∈ Icc 0 (T-(t-d)) := ⟨hd.le,by linarith [ht.2]⟩
  have htime (r : ℝ) (hr : r ∈ Icc (0:ℝ) d) : t-d+r ∈ Icc (δ/2) T :=
    Icc_subset_Icc hs₀ le_rfl (add_time (Icc_subset_Icc_right hd'.2 hr))
  have hv := hp hγ hg hs (restrict_solution hlate hd') (min_le_right _ _)
    (fun r hr => h hγ hg hs hu hi he _ (htime _ hr))
    (fun r hr => hj hγ hg hs hu hi hm _ (Icc_subset_Icc_left (half_pos hδ).le (htime _ hr))) le_rfl
  simpa [translateTime] using hv

end Seed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
