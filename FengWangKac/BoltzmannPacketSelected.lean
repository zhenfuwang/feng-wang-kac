import FengWangKac.BoltzmannPacketTruncation

/-! # Assembling a localized packet decomposition with a uniform constant -/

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

theorem split_of_truncation [IsFiniteMeasure ν] [IsFiniteMeasure μ₁]
    (hR : 0 < R) (he : μ = ν + current μ₁ R)
    (ho : Offsets (μ₁.restrict (close R)) R M)
    (hs : ν.real (close R)ᶜ + 2*μ₁.real (close R)ᶜ ≤ M*exp (-40*R^2)) :
    Nonempty (Split μ R M) := by
  refine ⟨μ₁.restrict (close R),ν.restrict (close R),
    ν.restrict (close R)ᶜ + current (μ₁.restrict (close R)ᶜ) R,
    inferInstance,inferInstance,?_,ho,?_,?_⟩
  · filter_upwards [ae_restrict_mem (close_meas R)] with v hv
    simpa only [Near,axis,zero_smul,sub_zero] using (show ‖v‖ ≤ R/500 from hv)
  · rw [measureReal_add_apply]
    refine (add_le_add le_rfl (current_mass hR)).trans ?_
    simpa only [Measure.real,Measure.restrict_apply_univ] using hs
  · rw [add_add_add_comm,Measure.restrict_add_restrict_compl (close_meas R),
      ← current_add,Measure.restrict_add_restrict_compl (close_meas R)]
    exact he

def splitConstant (ε C : ℝ) :=
  1 + (C+totalAllowance ε) + 2*(ε*radialMass 0) + ε*radialMass 1

theorem splitConstant_pos (hε : 0 < ε) (hC : 0 ≤ C) : 0 < splitConstant ε C := by
  have := totalAllowance_nonneg hε
  have h₀ := radialMass_nonneg 0
  have h₁ := radialMass_nonneg 1
  unfold splitConstant
  positivity

theorem Assembly.selected [IsFiniteMeasure μ] (h : Assembly μ ν B ε C)
    (hB : 10^14 ≤ B) (k : ℕ) : Nonempty (Split μ (scale k) (splitConstant ε C)) := by
  have hb := zero_le_one.trans h.width
  have he := h.coefficient
  have hc := h.constant
  haveI := h.finite
  haveI := h.except_finite k
  haveI := offset_finite hb he (scale_pos k)
  have ht := totalAllowance_nonneg he
  have h₀ := mul_nonneg he.le (radialMass_nonneg 0)
  have h₁ := mul_nonneg he.le (radialMass_nonneg 1)
  apply split_of_truncation (μ₁ := offset B ε (scale k)) (scale_pos k) (h.without k)
  · exact offset_control hb he (scale_pos k) (splitConstant_pos he hc)
      (by unfold splitConstant; linarith) (by unfold splitConstant; linarith)
  refine (add_le_add (h.central_tail hB k) (mul_le_mul_of_nonneg_left
    (offset_remote hB he (scale_pos k)) zero_le_two)).trans ?_
  rw [← mul_assoc 2,← add_mul]
  exact mul_le_mul_of_nonneg_right (by unfold splitConstant; linarith) (exp_pos _).le

end Packets

end FengWangKac.Boltzmann
