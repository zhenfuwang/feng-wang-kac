import FengWangKac.BoltzmannPacketOffsetLower

/-! # Densities contributed by the two packets at a fixed scale -/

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

theorem line_sites (hR : 0 < R) : Sites (lineSites R) :=
  ⟨inferInstance,(lineSites_support hR).mono (fun _ h => h.1),(lineSites_charge hR).1⟩

theorem ring_sites (hR : 0 < R) : Sites (ringSites R) :=
  ⟨⟨by rw [ringSites,Measure.smul_apply,smul_eq_mul]; finiteness⟩,
    Measure.ae_smul_measure (line_sites hR).support _,(ringSites_charge hR).1⟩

def ringProfile (B ε R : ℝ) (v : Velocity) := ε * blend B (ringSites R) v

theorem ring_meas (hB : 1 ≤ B) (ε : ℝ) (hR : 0 < R) : Measurable (ringProfile B ε R) :=
  measurable_const.mul ((regular_shape B).superpose_smooth hB (ring_sites hR)).continuous.measurable

theorem ring_nonneg (hε : 0 < ε) (B R : ℝ) (v : Velocity) : 0 ≤ ringProfile B ε R v :=
  mul_nonneg hε.le (integral_nonneg fun _ => (exp_pos _).le)

theorem line_integrable (hB : 1 ≤ B) (hR : 0 < R) (ε : ℝ) (v : Velocity) :
    Integrable (fun s => offsetDensity B ε R (v-axis s)) (centers R) := by
  have hi := ((regular_shape B).integrable hB (line_sites hR) v).left_of_add_measure
  have hj := (integrable_map_measure ((regular_shape B).translated v).aestronglyMeasurable
    (atLine_measurable R).aemeasurable).mp hi
  exact (hj.const_mul (siteWeight R)).const_mul ε

theorem ring_eval (hB : 1 ≤ B) (hR : 0 < R) (ε : ℝ) (v : Velocity) :
    ringProfile B ε R v = (∫ s, offsetDensity B ε R (v-axis s) ∂centers R) +
      offsetDensity B ε R (v-axis (-R)) := by
  have hi := (regular_shape B).integrable hB (line_sites hR) v
  rw [ringProfile,blend,superpose,ringSites,integral_smul_measure,
    ENNReal.toReal_ofReal (siteWeight_pos hR).le,smul_eq_mul,lineSites,
    integral_add_measure hi.left_of_add_measure hi.right_of_add_measure,
    integral_map (atLine_measurable R).aemeasurable
      ((regular_shape B).translated v).aestronglyMeasurable,integral_dirac]
  simp only [atLine,offsetDensity,integral_const_mul,mul_add]

theorem tail_series (hB : 1 ≤ B) (ε : ℝ) (v : Velocity) :
    HasSum (fun j => ringProfile B ε (scale j) v) (ε*tails B v) :=
  (hasSum_integral_measure (μ := fun j => ringSites (scale j))
    ((regular_shape B).integrable hB tail_sites v)).mul_left ε

end Packets

end FengWangKac.Boltzmann
