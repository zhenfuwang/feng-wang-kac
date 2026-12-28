import FengWangKac.BoltzmannAppendixSkew

/-! # Contractive compression of the two post-collisional directions -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
namespace Transport
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}

theorem compression (θ : ℝ) (F : Frame) (ξ : Velocity) :
    ‖leftJet θ F ξ‖^2 + ‖rightJet θ F ξ‖^2 ≤ ‖ξ‖^2 := by
  rw [leftJet,rightJet,norm_smul,norm_smul,mul_pow,mul_pow,norm_add_sq_real,norm_sub_sq_real]
  simp only [Real.norm_eq_abs,sq_abs]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (outgoingJet_le θ F ξ) 2]

theorem leftJet_le (θ : ℝ) (F : Frame) (ξ : Velocity) : ‖leftJet θ F ξ‖ ≤ ‖ξ‖ :=
  le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans
    (compression θ F ξ)) (norm_nonneg _)

theorem rightJet_le (hθ : FoldAngle θ) (F : Frame) (ξ : Velocity) :
    ‖rightJet θ F ξ‖ ≤ sin θ * ‖ξ‖ := by
  have hs := hθ.sin_nonneg
  have hc := sub_nonneg.mpr (cos_le_one θ)
  rw [right_split]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (1-cos θ)/2),
    Real.norm_of_nonneg (by positivity : 0 ≤ sin θ/2)]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (twist_le F ξ) (by positivity))).trans ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  linarith only [hθ.defect,mul_le_mul_of_nonneg_left (sin_le_one θ) hs]

theorem rightJet_small (hθ : FoldAngle θ) (F : Frame) (hξ : ‖ξ‖ = 1) :
    ‖rightJet θ F ξ‖ ≤ θ := by
  simpa only [hξ,mul_one] using (rightJet_le hθ F ξ).trans
    (mul_le_mul_of_nonneg_right (Real.sin_le hθ.1.le) (norm_nonneg ξ))

def compressed (θ : ℝ) (F : Frame) (a b : ℝ) (ξ : Velocity) :=
  √a * ‖leftJet θ F ξ‖ + √b * ‖rightJet θ F ξ‖

theorem compressed_nonneg (θ : ℝ) (F : Frame) (a b : ℝ) (ξ : Velocity) :
    0 ≤ compressed θ F a b ξ := by unfold compressed; positivity

theorem compressed_sq (ha : 0 ≤ a) (hb : 0 ≤ B) (θ : ℝ) (F : Frame) (hξ : ‖ξ‖ = 1) :
    compressed θ F a B ξ ^ 2 ≤ a + B := by
  have hh := compression θ F ξ
  rw [hξ,one_pow] at hh
  have he := mul_le_mul_of_nonneg_left hh (add_nonneg ha hb)
  have h₁ := sq_sqrt ha
  have h₂ := sq_sqrt hb
  unfold compressed
  rw [← h₁,← h₂] at he
  rw [show a+B = (√a)^2 + (√B)^2 by rw [h₁,h₂]]
  nlinarith only [he,sq_nonneg (√a * ‖rightJet θ F ξ‖ - √B * ‖leftJet θ F ξ‖)]

theorem compressed_local (hθ : FoldAngle θ) (F : Frame) (hξ : ‖ξ‖ = 1) (a B : ℝ) :
    compressed θ F a B ξ ≤ √a + θ * √B := by
  rw [compressed,mul_comm θ]
  exact add_le_add (mul_le_of_le_one_right (sqrt_nonneg _) ((leftJet_le θ F ξ).trans_eq hξ))
    (mul_le_mul_of_nonneg_left (rightJet_small hθ F hξ) (sqrt_nonneg _))

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
