import FengWangKac.BoltzmannHSLuSmooth

/-! # Microscopic jump control for nonlinear empirical observations -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.PairLimit
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}


open Appendix.Regularized Viscosity
open Partial.Smoothing
variable {P : Scheme b γ f} {Z : ∀ n, ℝ → State n}
variable {J₁ J₂ : Pair → ℝ} {X₁ X₂ : Configuration n → ℝ} {i₁ i₂ : Fin n}

variable {W₀ W' : Rate} {F F' : Event → ℝ} {X₀ : Spin}
variable {V₀ : Event} {M₀ : ℝ≥0∞}


namespace Action

variable {χ : ℝ → ℝ}

def scaled (ψ : Velocity → ℝ) (χ : ℝ → ℝ) (V : Configuration n) :=
  (n:ℝ) * χ (empiricalAverage ψ V)

theorem scaled_test (hc : Continuous ψ) (hb : ∀ v, |ψ v| ≤ 1) (hχ : Continuous χ)
    (n : ℕ) : ∃ M : ℝ, Test (scaled (n := n) ψ χ) M := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1:ℝ) 1) hχ.continuousOn
  refine ⟨(n:ℝ)*|M|,⟨(continuous_const.mul
    (hχ.comp (continuous_empiricalAverage hc))).measurable,by positivity,fun V => ?_⟩⟩
  rw [scaled,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ n from Nat.cast_nonneg n)]
  exact mul_le_mul_of_nonneg_left ((hM _ (abs_le.mp (abs_empiricalAverage_le hb V))).trans
    (le_abs_self _)) (Nat.cast_nonneg _)

theorem scaled_jump (hn : 2 ≤ n) (hb : ∀ v, |ψ v| ≤ 1)
    (hχ : ∀ x y, |x| ≤ 1 → |y| ≤ 1 → |χ x - χ y| ≤ M * |x-y|)
    (hij : i₁ ≠ i₂) (V : Configuration n) (σ : Direction) :
    |scaled ψ χ (collide i₁ i₂ V σ) - scaled ψ χ V| ≤
      M * |pairDelta ψ (extract i₁ i₂ V) σ| := by
  have ht : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have he : (n:ℝ) * (empiricalAverage ψ (collide i₁ i₂ V σ) - empiricalAverage ψ V) =
      pairDelta ψ (extract i₁ i₂ V) σ := by
    simp only [empiricalAverage,← sub_div,mul_div_cancel₀ _ ht,
      sum_collide ψ hij,decompose_sum ψ hij,pairDelta,pairSum,extract]
    ring
  rw [scaled,scaled,← mul_sub,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ n from Nat.cast_nonneg n),← he,abs_mul,
    abs_of_nonneg (show (0:ℝ) ≤ n from Nat.cast_nonneg n),mul_left_comm M]
  exact mul_le_mul_of_nonneg_left
    (hχ _ _ (abs_empiricalAverage_le hb _) (abs_empiricalAverage_le hb _)) (Nat.cast_nonneg _)

theorem scaled_carre (hn : 2 ≤ n) (hb : b.Folded) (hγ : VerySoft γ)
    (hw : ∀ z, W₀ z ≤ full b γ z) (hp : ∀ v, |ψ v| ≤ 1) (hψ : Small ψ B)
    (hχ : ∀ x y, |x| ≤ 1 → |y| ≤ 1 → |χ x - χ y| ≤ M * |x-y|)
    (V : Configuration n) :
    carreMean W₀ (scaled ψ χ) V ≤ ((M*B)^2/2 * b.betaTwo) / 2 := by
  have hh (i j : Fin n) (hi : i < j) :
      carreStep W₀ i j (scaled ψ χ) V ≤ (M*B)^2/2 * b.betaTwo := by
    rw [carreStep,← b.second_integral (incoming (extract i j V)),← integral_const_mul]
    exact (le_abs_self _).trans (norm_integral_le_of_norm_le
      ((b.second_integrable _).const_mul _)
      (ae_of_all _ fun σ => square_bound hγ hb hw hψ _ σ (scaled_jump hn hp hχ hi.ne V σ)))
  refine (mul_le_mul_of_nonneg_left (pairs_mono hh) (normalization_pos hn).le).trans ?_
  have he := twice_normalization (A := fun _ _ : Fin n => (M*B)^2/2*b.betaTwo)
    hn (fun _ _ _ => rfl)
  linarith only [he]

theorem scaled_mean (hn : 2 ≤ n) (X₁ : Configuration n → ℝ) (ψ : Velocity → ℝ)
    (χ : ℝ → ℝ) :
    (n:ℝ)⁻¹ * expectation X₁ (scaled ψ χ) = expectation X₁ (fun V =>
      χ (empiricalAverage ψ V)) := by
  have ht : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [expectation,scaled,mul_left_comm (X₁ _) (n:ℝ),integral_const_mul,
    inv_mul_cancel_left₀ ht]

end Action

end Continuation.PairLimit
end FengWangKac.Boltzmann
