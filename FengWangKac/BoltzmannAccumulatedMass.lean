import FengWangKac.BoltzmannAccumulatedTest

/-! # Weighted ball masses and their uniform second weight -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Accumulated
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}
open CriticalTail (Ready)
variable {J₁ : Spin} {j₁ : ℕ} {a₃ a₄ a₅ h₀ χ₀ ι E₁ N₂ : ℝ}
open WindowMass LocalMass.Interior LocalMass.Kato
variable {F₁ Z₂ : ℝ → ℝ} {e W₂ D₂ X₁ H₃ ζ₀ : ℝ}

def mass (f : Velocity → ℝ) (r : ℝ) (x : Velocity) := ∫ v in closedBall x r, f v

def peak (f : Velocity → ℝ) (j r : ℝ) :=
  sSup (Set.range fun x : Velocity => (bracket x ^ j)^3 * mass f r x)

theorem mass_nn (hf : Density f) (r : ℝ) (x : Velocity) : 0 ≤ mass f r x :=
  integral_nonneg hf.nonneg

theorem peak_le (h : ∀ x, (bracket x ^ j)^3 * mass f r x ≤ B) : peak f j r ≤ B := by
  apply csSup_le (range_nonempty _)
  rintro _ ⟨x,rfl⟩
  exact h x

theorem power_two (hn : j*6 ≤ n)
    (hf : Density f) (hr : r ∈ Ioc (0:ℝ) 1)
    (hm : Expected volume (Relaxation.weight n f) M) (x : Velocity) :
    (bracket x ^ j)^3 * ((bracket x ^ j)^3 * mass f r x) ≤ 2^n*M := by
  have hx := bracket_pos x
  rw [← mul_assoc,← sq,← pow_mul,← Real.rpow_mul_natCast hx.le]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (mass_nn hf r x))
    (moment_ball hf hr hm x)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (bracket_ge_one x) (by norm_num; exact hn)

theorem bounded (hj : 0 < j) (hl : S.Limit φ u) :
    ∃ B > (0:ℝ), ∀ t ≥ 0, ∀ r ∈ Ioc (0:ℝ) 1, ∀ x,
      (bracket x ^ j)^3 * ((bracket x ^ j)^3 * mass (u t) r x) ≤ B := by
  obtain ⟨n,hn⟩ := exists_nat_gt (j*6)
  have hn' : 0 < n := by exact_mod_cast lt_trans (by positivity : 0 < j*6) hn
  obtain ⟨M,hM,hm⟩ := hl.moment n hn'
  refine ⟨2^n*M,by positivity,fun t ht _ hr x => ?_⟩
  exact power_two hn.le (hl.density t ht) hr (hm t ht) x

theorem le_peak (hj : 0 < j) (hl : S.Limit φ u) (ht : 0 ≤ t) (hr : r ∈ Ioc (0:ℝ) 1)
    (x : Velocity) : (bracket x ^ j)^3 * mass (u t) r x ≤ peak (u t) j r := by
  obtain ⟨B,hB,h⟩ := bounded hj hl
  refine le_csSup (s := Set.range fun v => (bracket v ^ j)^3 * mass (u t) r v) ?_ ⟨x,rfl⟩
  refine ⟨B,?_⟩
  rintro _ ⟨v,rfl⟩
  have hv := bracket_pos v
  have hm := mass_nn (hl.density _ ht) r v
  exact (le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (Real.one_le_rpow (bracket_ge_one v) hj.le))).trans (h t ht r hr v)

end Accumulated
end FengWangKac.Boltzmann.Continuation.Viscosity
