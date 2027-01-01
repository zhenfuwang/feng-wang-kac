import FengWangKac.BoltzmannSpatialMomentBill

/-! # Control of the signed moment production with quadratic mass growth -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace SpatialMoment
open Relaxation Continuation.Uniform LocalMass.Interior


variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}

variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}


variable {p₀ p₁ : ℝ}

theorem production_bound (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hs : 0 ≤ s) (hα : α ∈ Ioo (-3:ℝ) (-2)) (hB : CapMass.Growth f 0 B 2) (h₁ : 1 ≤ B)
    (hM : moment 2 f ≤ M) (hη : 0 < η) (hK : 1 ≤ K)
    (hsmall : 2 * η * (M + penalty α B) ≤ 1 / 200)
    (hq : ∀ r ≥ 0, 2 * Uniform.bound n * r ^ (γ + 2) ≤ η * r ^ (α + 2) + K) :
    (∫ v, Uniform.test n s v * softQ b γ f v) ≤
      b.betaTwo / 2 * (Uniform.residual n (K + 1) η / (1 + s) ^ 2 * M - Uniform.dissipation n s f / 200) := by
  have hm := majorant_bound hf hs hα hB h₁ hM hη
    (show 0 < K + 1 by linarith) hsmall n b
  have hi := (Relaxation.cover hb γ).integral_tendsto_of_countably_generated hm.integrable
  have hh := le_of_tendsto_of_tendsto ((test_cut_limit hf hb hγ hs n).const_mul 4) hi
    ((eventually_good_cut hb).mono fun _ h => Uniform.cut_integral hf h hγ hs hη hK hq hm.integrable)
  linarith only [hh.trans hm.le]

theorem response_growth (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hs : 0 ≤ s) (hα : α ∈ Ioo (-3:ℝ) (-2)) (hB : CapMass.Growth f 0 B 2) (h₁ : 1 ≤ B)
    (hM : moment 2 f ≤ M) (hη : 0 < η) (hK : 1 ≤ K)
    (hsmall : 2 * η * (M + penalty α B) ≤ 1 / 200)
    (hq : ∀ r ≥ 0, 2 * Uniform.bound n * r ^ (γ + 2) ≤ η * r ^ (α + 2) + K) :
    Uniform.response n (Uniform.clockRate b) s b γ f ≤
      b.betaTwo / 2 * (Uniform.residual n (K + 1) η * M) / (1 + s) ^ 2 := by
  exact (add_le_add (growth_mean hf (clockRate_pos b).le hs n).le
    (production_bound hf hb hγ hs hα hB h₁ hM hη hK hsmall hq)).trans_eq (by unfold Uniform.clockRate; ring)

end SpatialMoment
end FengWangKac.Boltzmann.Continuation.Viscosity
