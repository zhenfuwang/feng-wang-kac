import FengWangKac.BoltzmannPacketCandidate

/-! # Rescaling the envelopes of the packet offsets -/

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

def dilate (R : ℝ) (f : Velocity → ℝ) (v : Velocity) := R^3 * f (R • v)

theorem dilate_integrable (hR : 0 < R) (hf : Integrable f) : Integrable (dilate R f) :=
  (hf.comp_smul hR.ne').const_mul _

theorem dilate_integral (hR : 0 < R) (f : Velocity → ℝ) : ∫ v, dilate R f v = ∫ v, f v := by
  unfold dilate
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg _ _ _ (hR := hR.le),smul_eq_mul]
  simp only [Velocity,finrank_euclideanSpace_fin]
  rw [← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

def radialExp (N : ℕ) (v : Velocity) := ‖v‖^N * exp (-‖v‖)

theorem radialExp_integrable (N : ℕ) : Integrable (radialExp N) := by
  let f (r : ℝ) := r^N * exp (-r)
  change Integrable (fun v : Velocity => f ‖v‖)
  rw [integrable_fun_norm_addHaar]
  have hi := integrableOn_rpow_mul_exp_neg_rpow (by linarith [Nat.cast_nonneg (α := ℝ) (2+N)] : (-1:ℝ) < (↑(2+N:ℕ) : ℝ))
    (le_rfl : (1:ℝ) ≤ 1)
  simpa only [f,Velocity,finrank_euclideanSpace_fin,smul_eq_mul,Nat.reduceSub,
    Real.rpow_natCast,rpow_one,pow_add,mul_assoc] using hi

theorem radialExp_nonneg (N : ℕ) (v : Velocity) : 0 ≤ radialExp N v := by
  unfold radialExp
  positivity

def radialMass (N : ℕ) := ∫ v, radialExp N v

theorem radialMass_nonneg (N : ℕ) : 0 ≤ radialMass N :=
  integral_nonneg (radialExp_nonneg N)

theorem radial_expected (hR : 0 < R) (N : ℕ) :
    Expected volume (dilate R (radialExp N)) (radialMass N) :=
  ⟨dilate_integrable hR (radialExp_integrable _),(dilate_integral hR _).le⟩

end Packets

end FengWangKac.Boltzmann
