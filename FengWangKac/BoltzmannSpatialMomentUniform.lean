import FengWangKac.BoltzmannSpatialMomentResponse

/-! # Uniform moments from a quadratic mass bound and the initial energy -/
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

private theorem choose_small (x : ℝ) : ∃ η > (0 : ℝ), 2 * η * x ≤ 1 / 200 := by
  have hh : 0 < 1 + |x| := by positivity
  refine ⟨1 / (400 * (1 + |x|)), by positivity, ?_⟩
  field_simp
  linarith only [le_abs_self x]

/-- A quadratic bound on local mass suffices for the uniform moment estimate.
The constant does not depend on the angular collision frequency or the time horizon. -/
theorem from_growth (h₀ : VerySoft γ₀) (n : ℕ) (h₁ : 1 ≤ B) (M : ℝ) :
    ∃ K > (0 : ℝ), ∀ ⦃b : Angular⦄ ⦃γ τ c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      b.Folded → γ ∈ Icc γ₀ (-2) → LogSolution b γ u τ c C a A L →
      moment 2 (u 0) ≤ M →
      ∀ t ∈ Icc 0 τ, (∀ r ∈ Ioo 0 t, CapMass.Growth (u r) 0 B 2) →
      moment (2 * (n + 6)) (u t) ≤ moment (2 * (n + 6)) (u 0) + K := by
  obtain ⟨α,hα,hα'⟩ := exists_between h₀.1
  have ha : α ∈ Ioo (-3:ℝ) (-2) := ⟨hα,hα'.trans_le h₀.2⟩
  obtain ⟨η,hη,hsmall⟩ := choose_small (M + penalty α B)
  obtain ⟨K,hK,hq⟩ := Uniform.split_power hα' h₀.2 hη (mul_pos zero_lt_two (bound_pos n))
  let R := Uniform.residual n (K + 1) η * M
  refine ⟨1 + |400 * R|, by positivity, ?_⟩
  intro b γ τ c C a A L u hb hγ hu hM t ht hB
  have hγ' : VerySoft γ := ⟨h₀.1.trans_le hγ.1, hγ.2⟩
  have hR : 0 ≤ R := mul_nonneg (residual_pos (by linarith : 0 < K + 1) hη n).le
    ((moment_nonneg hu.initial.density 2).trans hM)
  refine le_trans ?_ (add_le_add_left ((le_abs_self (400 * R)).trans
    (le_add_of_nonneg_left zero_le_one)) _)
  refine Uniform.barrier hu hb hγ' ht hR ?_
  intro r hr
  have hr' : r ∈ Icc 0 τ := ⟨hr.1.le, hr.2.le.trans ht.2⟩
  have hf := hu.slice _ hr'
  have he := energy_conserved hf hu.initial (LongTime.moments hu hb hγ' hr')
  exact response_growth hf hb hγ' (remaining_nonneg (clockRate_pos b).le hr.2.le)
    ha (hB _ hr) h₁ (he.trans_le hM) hη hK hsmall (hq γ hγ)

end SpatialMoment
end FengWangKac.Boltzmann.Continuation.Viscosity
