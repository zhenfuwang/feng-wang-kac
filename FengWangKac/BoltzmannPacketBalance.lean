import FengWangKac.BoltzmannPacketBudget

/-! # Exact normalization by four Gaussian components -/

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

def core (a : ℝ) (z w v : Velocity) :=
  (1/4:ℝ)*(thermal a 0 v + thermal a ((-4:ℝ) • z) v + thermal a w v + thermal a (-w) v)

def candidate (B ε m a : ℝ) (z w v : Velocity) :=
  (1+m)⁻¹*(core a z w v + ε*tails B v)

theorem core_totals (ha : 0 < a) (z w : Velocity) :
    Totals (core a z w) 1 (-z) (3*a+4*‖z‖^2+‖w‖^2/2) := by
  have h := (((thermal_totals ha 0).add (thermal_totals ha ((-4:ℝ) • z))).add
    (thermal_totals ha w)).add (thermal_totals ha (-w))
  convert h.mul (1/4) using 1
  · norm_num
  · module
  · rw [norm_smul,Real.norm_eq_abs,norm_neg,norm_zero]
    norm_num
    ring

theorem Budget.candidate_totals (h : Budget B ε m z A) (ha : a ∈ Ioc (0:ℝ) (1/2)) :
    Totals (candidate B ε m a z (axis (correction m z A a))) 1 0 3 := by
  have hm : 0 < 1 + m := by linarith [h.mass.1]
  have he := (core_totals ha.1 z (axis (correction m z A a))).add h.totals
  convert he.mul (1+m)⁻¹ using 1
  · rw [inv_mul_cancel₀ hm.ne']
  · simp
  · rw [axis_norm,sq_abs,h.correction_sq ha]
    field_simp
    ring

theorem core_floor (ha : 0 < a) (z w v : Velocity) :
    bell (thermalScale a/4) (1/(2*a)) v ≤ core a z w v := by
  have he : bell (thermalScale a/4) (1/(2*a)) v = (1/4:ℝ)*thermal a 0 v := by
    rw [thermal,sub_zero,bell,bell]
    ring
  rw [he,core]
  linarith [(thermal_density ha ((-4:ℝ) • z)).pos v,
    (thermal_density ha w).pos v,(thermal_density ha (-w)).pos v]

theorem candidate_floor (h : Budget B ε m z A) (ha : 0 < a) (w v : Velocity) :
    bell ((1+m)⁻¹*(thermalScale a/4)) (1/(2*a)) v ≤ candidate B ε m a z w v := by
  rw [bell,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((core_floor ha z w v).trans (le_add_of_nonneg_right
    (mul_nonneg h.positive.le (tails_nonneg B v)))) (by have := h.mass.1; positivity)

end Packets

end FengWangKac.Boltzmann
