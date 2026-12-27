import FengWangKac.BoltzmannPacketLogDerivative

/-! # Gaussian bounds and log regularity for probability mixtures -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Packets
open Matching
variable {j₀ k₀ : ℕ} {ε₀ δ₀ : ℝ}
open InformationTheory
variable {π₁ : ℕ → ℝ → Measure Velocity} {X : ∀ n, 2 ≤ n → ℝ → State n}
variable {U₁ U₂ : Set ℝ} {S₁ S₂ : Set Direction}
variable {μ₁ μ₂ μ₃ μ₄ : Measure Velocity} {G₁ G₂ : Pair → ℝ} {A₀ : ℝ}
variable {curve : ℝ → Measure Velocity}
variable {N j₁ m₁ : ℕ} {w₀ f₁ f₂ f₃ : ℝ → Velocity → ℝ} {P₀ P₃ : ℝ → Velocity → E}
variable {x₃ : Velocity} {b₀' : ℝ}
variable {Λ Λ₁ Λ₂ : Measure (ℝ × Velocity)} {a₁ : ℝ × Velocity}

theorem Sites.slice (hΛ : Sites Λ) (hB : 1 ≤ B) (hc : 0 < c)
    (hf : ∀ v, bell c B v ≤ blend B Λ v) (hm : ∫ v, blend B Λ v = 1) :
    ∃ C L : ℝ, LogSlice (blend B Λ) c C (1/512) B L ∧
      ∀ v, ‖fderiv ℝ (fderiv ℝ (logDensity (blend B Λ))) v‖ ≤ L * bracket v^2 := by
  have hp := floor_pos_of_bound hc hf
  have hs : ContDiff ℝ 2 (blend B Λ) :=
    contDiff_infty.mp ((regular_shape B).superpose_smooth hB hΛ) 2
  obtain ⟨C,hC,hg⟩ := (regular_shape B).gaussian hB hΛ
  obtain ⟨D,hD,hd⟩ := hΛ.first hB hc hf
  obtain ⟨E,hE,he⟩ := hΛ.second hB hc hf
  obtain ⟨h₁,h₂⟩ := log_derivatives hs hp hd he
  let L := D + (E+D^2)
  have hL : 0 ≤ L := by unfold L; positivity
  have h₂' : ∀ v, ‖fderiv ℝ (fderiv ℝ (logDensity (blend B Λ))) v‖ ≤ L * bracket v^2 :=
    fun v => (h₂ v).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD) (sq_nonneg _))
  refine ⟨C+1,L,⟨⟨hp,hm⟩,⟨hc,by positivity,by norm_num,by linarith,hf,?_⟩,
    LogControl.of_second hL (hs.log (fun v => (hp v).ne')) ?_ h₂'⟩,h₂'⟩
  · intro v
    exact (le_abs_self _).trans ((hg v).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (exp_pos _).le))
  · intro v
    exact (h₁ v).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (bracket_pos v).le)

end Packets

end FengWangKac.Boltzmann
