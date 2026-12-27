import FengWangKac.BoltzmannPacketTailSites

/-! # Mass, momentum and energy of finite sums of densities -/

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

structure Totals (f : Velocity → ℝ) (m : ℝ) (z : Velocity) (A : ℝ) : Prop where
  massInt : Integrable f
  energyInt : Integrable (fun v => ‖v‖^2*f v)
  mass : ∫ v, f v = m
  momentum : (∫ v, f v • v) = z
  energy : (∫ v, ‖v‖^2*f v) = A

theorem Totals.firstInt (h : Totals f m z A) : Integrable (fun v => f v • v) := by
  refine (h.massInt.norm.add'' h.energyInt.norm).mono'
    (h.massInt.aestronglyMeasurable.smul aestronglyMeasurable_id) (ae_of_all _ fun v => ?_)
  rw [norm_smul,norm_mul,Real.norm_of_nonneg (sq_nonneg _),mul_comm ‖f v‖,← one_add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖v‖-1)]) (norm_nonneg _)

theorem Totals.add (h : Totals f m z A) (h' : Totals g r w C) :
    Totals (fun v => f v + g v) (m+r) (z+w) (A+C) := by
  refine ⟨h.massInt.add'' h'.massInt,?_,(integral_add h.massInt h'.massInt).trans
    (congrArg₂ (· + ·) h.mass h'.mass),?_,?_⟩
  · simp_rw [mul_add]
    exact h.energyInt.add'' h'.energyInt
  · simp_rw [add_smul]
    rw [integral_add h.firstInt h'.firstInt,h.momentum,h'.momentum]
  · simp_rw [mul_add]
    rw [integral_add h.energyInt h'.energyInt,h.energy,h'.energy]

theorem Totals.mul (h : Totals f m z A) (s : ℝ) :
    Totals (fun v => s*f v) (s*m) (s • z) (s*A) := by
  refine ⟨h.massInt.const_mul s,?_,by rw [integral_const_mul,h.mass],?_,?_⟩
  · simp_rw [mul_left_comm _ s]
    exact h.energyInt.const_mul s
  · simp_rw [mul_smul]
    rw [integral_smul,h.momentum]
  · simp_rw [mul_left_comm _ s]
    rw [integral_const_mul,h.energy]

theorem tail_totals (hB : 1 ≤ B) :
    ∃ m z A, 0 ≤ m ∧ 0 ≤ A ∧ Totals (tails B) m z A := by
  let F := tail_sites.schwartz hB
  refine ⟨_,_,_,integral_nonneg (tails_nonneg B),integral_nonneg
    (fun v => mul_nonneg (sq_nonneg ‖v‖) (tails_nonneg B v)),F.integrable,?_,rfl,rfl,rfl⟩
  have hi : Integrable (fun v => ‖v‖^2 * ‖tails B v‖) := F.integrable_pow_mul volume 2
  simpa only [Real.norm_of_nonneg (tails_nonneg B _)] using hi

end Packets

end FengWangKac.Boltzmann
