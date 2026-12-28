import FengWangKac.LandauWalkGenerator

/-! # Exact quotient identities and contractions for probability averages -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Walk

variable {W : Field} {F G : Params → ℝ} {θ : Params}
variable {μ : Measure Velocity} {g₀ g₁ : Velocity → Velocity → ℝ}
variable {𝓜 : Model R}

theorem rate_eq (𝓜 : Model R) (hd : 0 < δ) (hf : ContDiff ℝ ∞ f) (x : Velocity) :
    rate 𝓜 δ f x = mix (fun i => mean 𝓜.law (quotient (𝓜.field i) δ f)) x +
      reaction 𝓜.source f x := by
  unfold rate step sweep mix
  simp_rw [fun i => quotient_mean 𝓜.law (𝓜.regular i) hf]
  rw [← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  field_simp
  ring

theorem mix_abs {U : Fin 3 → Velocity → ℝ} (hb : ∀ i, |U i x| ≤ M) : |mix U x| ≤ M :=
  abs_le.mpr (mix_interval fun i => abs_le.mp (hb i))

theorem mix_diff {U V : Fin 3 → Velocity → ℝ} (hb : ∀ i, |U i x - V i x| ≤ M) :
    |mix U x - mix V x| ≤ M := by
  unfold mix
  rw [← mul_sub,← Finset.sum_sub_distrib]
  exact mix_abs (U := fun i x => U i x - V i x) hb

theorem mean_abs (ρ : Law R) (hb : ∀ w, ‖w‖ ≤ R → |g₀ w x| ≤ M) :
    |mean ρ g₀ x| ≤ M := by
  have hi : ∀ᵐ w ∂ρ.measure, ‖g₀ w x‖ ≤ M :=
    ρ.bound.mono fun w hw => (Real.norm_eq_abs _).trans_le (hb w hw)
  simpa [mean] using norm_integral_le_of_norm_le_const hi

theorem mean_diff (ρ : Law R) (h : Integrable (fun w => g₀ w x) ρ.measure)
    (h' : Integrable (fun w => g₁ w x) ρ.measure)
    (hb : ∀ w, ‖w‖ ≤ R → |g₀ w x - g₁ w x| ≤ M) :
    |mean ρ g₀ x - mean ρ g₁ x| ≤ M := by
  rw [mean,mean,← integral_sub h h']
  exact mean_abs (g₀ := fun w x => g₀ w x - g₁ w x) ρ hb

end Walk

end Landau

end FengWangKac
