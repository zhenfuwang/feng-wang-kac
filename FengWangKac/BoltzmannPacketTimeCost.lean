import FengWangKac.BoltzmannPacketInformationWindow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The eighth-power obstruction to the time-integrated gain bound -/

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
open Uniformization
variable {k₁ k₂ k₃ D₁ D₂ D₃ Q₀ P₀ γ₀ A₅ A₆ L₅ L₆ M₅ M₆ : ℝ}
variable {π₀' : Measure Pair} {m₀ : ℝ → ℝ} {S₃ S₄ : Set Pair}
variable {F₁ F₂ : Pair → ℝ} {v₁ v₂ : Velocity} {P' : Set Velocity}
variable {d₁ d₂ d₃ Q₁ Q₂ : ℝ}

def costInterval (R : ℝ) := Icc (exp (-20*R^2)) (exp (-12*R^2))

theorem cost_subset (R : ℝ) : costInterval R ⊆ window R :=
  Icc_subset_Icc (exp_le_exp.mpr (by nlinarith [sq_nonneg R])) le_rfl

theorem cost_integrable (c R : ℝ) :
    IntegrableOn (fun t => c*R^6/t) (costInterval R) := by
  exact (continuousOn_const.div continuousOn_id (fun t ht =>
    ((exp_pos _).trans_le ht.1).ne')).integrableOn_Icc

theorem cost_integral (c R : ℝ) :
    (∫ t in costInterval R, c*R^6/t) = 8*c*R^8 := by
  have h : exp (-20*R^2) ≤ exp (-12*R^2) := exp_le_exp.mpr (by nlinarith)
  simp only [costInterval,div_eq_mul_inv,integral_const_mul]
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h,
    integral_inv_of_pos (exp_pos _) (exp_pos _),
    Real.log_div (exp_pos _).ne' (exp_pos _).ne',Real.log_exp,Real.log_exp]
  ring

/-- The lower bound concerns the time-integrated coefficient only.
 It applies even when the coefficient is infinite. -/
def CostObstruction (W : Rate) (u : ℝ → Velocity → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, let R := scale j
    (∀ t ∈ costInterval R, ENNReal.ofReal (c*R^6/t) ≤ information W (u t) (3*R)) ∧
    ENNReal.ofReal (8*c*R^8) ≤ ∫⁻ t in costInterval R, information W (u t) (3*R)

theorem WindowCost.obstruction (hc : WindowCost W u) : CostObstruction W u := by
  obtain ⟨c,hc,h⟩ := hc
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with j hj
  let R := scale j
  have h₁ : ∀ t ∈ costInterval R, ENNReal.ofReal (c*R^6/t) ≤ information W (u t) (3*R) :=
    fun t ht => hj t (cost_subset R ht)
  refine ⟨h₁,?_⟩
  dsimp only
  rw [← cost_integral]
  exact integral_le_extended (cost_integrable _ _)
    ((ae_restrict_mem measurableSet_Icc).mono h₁)

theorem Example.cost_obstruction (h : Example f c C L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (he : DensityStart b γ u f T M B) :
    CostObstruction (largeRate b γ) u :=
  (he.window_cost h.data hb hγ).obstruction

end Packets

end FengWangKac.Boltzmann
