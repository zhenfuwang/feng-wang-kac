import FengWangKac.BoltzmannPacketThermal

/-! # Choosing the mass of the tails and the compensating centers -/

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

structure Budget (B ε m : ℝ) (z : Velocity) (A : ℝ) : Prop where
  positive : 0 < ε
  mass : m ∈ Icc (0:ℝ) (1/8)
  momentum : ‖z‖ ≤ 1/8
  energy : A ∈ Icc (0:ℝ) (1/8)
  totals : Totals (fun v => ε*tails B v) m z A

theorem budget_exists (hB : 1 ≤ B) : ∃ ε m z A, Budget B ε m z A := by
  obtain ⟨m,z,A,hm,hA,h⟩ := tail_totals hB
  let D := 1 + m + A + ‖z‖
  let ε := (8*D)⁻¹
  have hd : 0 < D := by unfold D; positivity
  have he : 0 < ε := by unfold ε; positivity
  have hs (l : ℝ) (hl : l ≤ D) : ε*l ≤ 1/8 := by
    rw [show ε = (8*D)⁻¹ from rfl,inv_mul_eq_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine ⟨ε,_,_,_,he,⟨mul_nonneg he.le hm,?_⟩,?_,⟨mul_nonneg he.le hA,?_⟩,h.mul ε⟩
  · exact hs m (by unfold D; linarith [norm_nonneg z])
  · rw [norm_smul,Real.norm_of_nonneg he.le]
    exact hs ‖z‖ (by unfold D; linarith)
  · exact hs A (by unfold D; linarith [norm_nonneg z])

def correction (m : ℝ) (z : Velocity) (A a : ℝ) :=
  √(2*(3*(1+m)-A-3*a-4*‖z‖^2))

theorem Budget.correction_sq (h : Budget B ε m z A) (ha : a ∈ Ioc (0:ℝ) (1/2)) :
    correction m z A a ^ 2 = 2*(3*(1+m)-A-3*a-4*‖z‖^2) := by
  apply Real.sq_sqrt
  nlinarith [h.mass.1,h.energy.2,ha.2,h.momentum,norm_nonneg z]

theorem Budget.correction_bound (h : Budget B ε m z A) (ha : a ∈ Ioc (0:ℝ) (1/2)) :
    ‖axis (correction m z A a)‖ ≤ 8 := by
  rw [axis_norm,abs_of_nonneg (show 0 ≤ correction m z A a from Real.sqrt_nonneg _)]
  nlinarith [h.correction_sq ha,h.mass.2,h.energy.1,ha.1,sq_nonneg ‖z‖]

theorem Budget.shift_bound (h : Budget B ε m z A) : ‖(-4:ℝ) • z‖ ≤ 8 := by
  rw [norm_smul,Real.norm_eq_abs]
  norm_num
  linarith [h.momentum]

end Packets

end FengWangKac.Boltzmann
