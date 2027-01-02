import FengWangKac.BoltzmannSeedWeightBudget

/-! # Selection of a common weighted Fisher slice by monotonicity in the angular law -/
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
namespace WeightedSeed
open Relaxation Seed Fisher Fisher.PowerWeight
variable {b' : Angular} {j₀ k₀ i₀ : ℕ}

theorem center_mono (hf : LogSlice f c C a A L) (hb : b.Folded) (hb' : b'.Folded)
    (hγ : VerySoft γ) (hle : ∀ x, full b γ x ≤ full b' γ x) :
    Center.diss b γ f ≤ Center.diss b' γ f := by
  have hi := (full b _).pair.law_integrable.mp (Center.cost_integrable hf hb hγ)
  have hj := (full b' _).pair.law_integrable.mp (Center.cost_integrable hf hb' hγ)
  refine ((full b γ).pair.law_integral (Center.cost f)).trans_le
    (le_trans ?_ ((full b' γ).pair.law_integral _).ge)
  apply integral_mono hi hj
  rintro ⟨p,σ⟩
  exact mul_le_mul_of_nonneg_right (hle _) (Center.cost_nonneg hf.density _)

theorem selection (hb : PowerAngles b β ν₀ (π/2) l D) (j : ℕ) :
    ∃ k : ℕ, ∀ ⦃c₀ A₀ I M δ : ℝ⦄, 0 < c₀ → 0 < A₀ → 0 < I → 0 < M → 0 < δ →
    ∃ K > (0:ℝ), ∀ ⦃b' : Angular⦄ ⦃β' : ℝ → ℝ⦄ ⦃ν₁ l' D' γ Λ T c C a A L : ℝ⦄
      ⦃u : ℝ → Velocity → ℝ⦄, PowerAngles b' β' ν₁ (π/2) l' D' → VerySoft γ →
      (∀ x, full b γ x ≤ full b' γ x) → SphereGap (unfolded b') Λ → γ^2 ≤ 4*Λ →
      LogSolution b' γ u T c C a A L → δ ≤ T → information (u 0) ≤ I →
      (∀ t ∈ Icc 0 T, ∀ v, bell c₀ A₀ v ≤ u t v) →
      (∀ t ∈ Icc 0 T, moment k (u t) ≤ M) →
      ∃ s ∈ Icc 0 T, info j (u s) ≤ K := by
  obtain ⟨k,hk⟩ := UniformScore.interpolation j hb
  refine ⟨k,?_⟩
  intro c₀ A₀ I M δ hc ha hi hm hd
  obtain ⟨Y,hY,hy⟩ := hk hc ha zero_lt_one
  refine ⟨4*I/δ + Y*M,by positivity,?_⟩
  intro b' β' ν₁ l' D' γ Λ T c C a A L u hb' hγ hle hg hs hu ht hI hl hM
  have hT := hd.trans_le ht
  have h₀ : T/2 ∈ Icc (0:ℝ) T := ⟨(half_pos hT).le,half_le_self hT.le⟩
  have h₁ := (Fisher.regular_antitone hu hb' hγ hg hs (left_mem_Icc.mpr hu.time) h₀ h₀.1).trans hI
  obtain ⟨s,ht',hd'⟩ := FisherCreation.cheap_slice hu hb' hγ hg hs hT h₁
  have hx : s ∈ Icc (0:ℝ) T := ⟨h₀.1.trans ht'.1,ht'.2⟩
  have h₂ := hy (hu.slice _ hx) (hl _ hx) hγ
  rw [one_mul] at h₂
  refine ⟨s,hx,h₂.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left (hM _ hx) hY))⟩
  exact (center_mono (hu.slice _ hx) hb.folded hb'.folded hγ hle).trans
    (hd'.trans (div_le_div_of_nonneg_left (by positivity) hd ht))

end WeightedSeed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
