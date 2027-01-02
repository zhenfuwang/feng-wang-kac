import FengWangKac.BoltzmannEntropyCompactProduct

/-! # A translation multiplier with a uniform small integral -/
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

theorem minor_one [IsProbabilityMeasure μ] (hb : b.Cutoff) (ζ : Velocity) :
    minor b μ ζ ≤ 1 := by
  let e := incoming (ζ,0)
  haveI := angleLaw_prob hb e
  have hi := angle_integrable hb e ((energy_cont (μ := μ)).comp (split_continuous ζ).snd)
  exact (integral_mono hi (integrable_const 1) (fun _ => energy_one _)).trans_eq (by simp)

theorem multiplier [IsProbabilityMeasure μ] (hb : b.Cutoff) (hR : 0 < R)
    (_hd : 0 < δ) (hz : ‖z‖ ≤ δ/R) (hh : R ≤ ‖ζ‖ → minor b μ ζ ≤ δ^2) :
    ‖wave ζ z-1‖^2 * minor b μ ζ ≤ 4*δ^2 := by
  rcases le_total R ‖ζ‖ with h|h
  · have hw := (norm_sub_le (wave ζ z) 1).trans_eq (by rw [wave_norm,norm_one])
    have hn := pow_le_pow_left₀ (norm_nonneg _) hw 2
    have h₁ := mul_le_mul_of_nonneg_left (hh h) (sq_nonneg ‖wave ζ z-1‖)
    nlinarith only [h₁,mul_le_mul_of_nonneg_right hn (sq_nonneg δ)]
  have h₁ : ‖wave ζ z-1‖ ≤ 2*δ := by
    have hu : ‖wave ζ z-1‖ ≤ 2*‖ζ‖*‖z‖ := by simpa using wave_shift ζ (-z)
    refine hu.trans ?_
    linarith only [(le_div_iff₀ hR).mp hz,mul_le_mul_of_nonneg_right h (norm_nonneg z)]
  exact (mul_le_of_le_one_right (sq_nonneg _) (minor_one hb ζ)).trans
    ((pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans_eq (by ring))

theorem comparison [IsProbabilityMeasure μ] (hb : b.Cutoff) (hd : 0 < δ)
    (hm : ‖wave ζ z-1‖^2 * minor b μ ζ ≤ 4*δ^2) :
    cross μ (gainLaw b μ μ) z ζ ≤ δ * (large b (energy μ) ζ + energy μ ζ) := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*δ)
  refine (product_bound hb ζ z hd).trans ?_
  unfold energy
  linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg ‖fourier μ ζ‖)]

end EntropyCompact
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
