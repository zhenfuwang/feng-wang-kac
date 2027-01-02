import FengWangKac.BoltzmannEntropyTimeSeedDistance

/-! # Uniform right time continuity from a single entropy production bound -/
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

theorem continuity (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1)
    (J K : ℝ) (hM : 0 < M) (hε : 0 < ε) :
    ∃ τ > (0:ℝ), ∀ ⦃u : ℝ → Velocity → ℝ⦄ ⦃γ T c C a A L : ℝ⦄,
      LogSolution b γ u T c C a A L → VerySoft γ →
      (∀ s ∈ Icc 0 T, ∀ v, u s v ≤ M) →
      (∀ s ∈ Icc 0 T, Relaxation.moment 4 (u s) ≤ J) → dissipationRate b γ (u 0) ≤ K →
      ∀ t ∈ Icc 0 T, t ≤ τ → velocityL1 (u t) (u 0) ≤ ε := by
  obtain ⟨η,hη,h⟩ := EntropyCompact.tolerance (rootPrice J) hε
  let W := η/(4*M)/3
  have hW : 0 < W := by unfold W; positivity
  obtain ⟨ρ,hρ,hρ'⟩ := choose_length (2*rootPrice J) hW
  let δ := ρ^2
  have hd : 0 < δ := pow_pos hρ _
  obtain ⟨ξ,hξ,hξ'⟩ := choose_length (2*M*δ⁻¹) hW
  obtain ⟨r,hr,hr'⟩ := EntropySeed.smooth hb J K hM hξ
  obtain ⟨B,hB,hB'⟩ := blur_lipschitz hr
  let X := δ⁻¹*B*((1+price M)*ClassicalUpgrade.moment b)
  obtain ⟨τ,hτ,hτ'⟩ := choose_length |X| hW
  refine ⟨τ,hτ,?_⟩
  intro u γ T c C a A L hu hγ hu' hj hk t ht ht'
  have hf := hu.initial
  have hg := hu.slice _ ht
  have hz := left_mem_Icc.mpr hu.time
  obtain ⟨hp,hm⟩ := EntropySeed.probe hf.density (hu' 0 hz) hd hr hB (hB' _ hf.density)
  have hx := EntropySeed.change hu (firstMoment hb hν) hγ hM hu' hp hm ht
  have hx' : X*t ≤ W :=
    (mul_le_mul (le_abs_self X) ht' ht.1 (abs_nonneg _)).trans hτ'
  have hh := EntropySeed.distance hf hg (hu' 0 hz) (hu' t ht) (hj t ht) hd
    (hr' hf hγ (hu' 0 hz) (hj 0 hz) hk) (EntropySeed.monotone hu hb.folded hγ ht)
    rfl (quadratic hp hm) (hx.trans hx')
  refine (h (fun v => (hg.density.pos v).le) (fun v => (hf.density.pos v).le)
    hg.continuous.measurable hf.continuous.measurable (EntropyCompact.root hg (hj t ht))
    (EntropyCompact.root hf (hj 0 hz)) (hh.trans ?_)).le
  rw [← le_div_iff₀' (by positivity),show √δ = ρ from Real.sqrt_sq hρ.le]
  unfold W at *
  linarith only [hρ',hξ']

end EntropySeed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
