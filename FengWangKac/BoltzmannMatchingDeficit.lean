import FengWangKac.BoltzmannMatchingRelabel
import FengWangKac.BoltzmannDeflection
import FengWangKac.BoltzmannMatchingEntropy

/-! # A two-label matching increment bounded independently of particle number -/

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

namespace Matching

def score (E : Set Pair) (V : Configuration n) : ℝ := number Finset.univ E V

def residual (i j : Fin n) (E : Set Pair) (V : Configuration n) : ℝ :=
  number ((Finset.univ.erase i).erase j) E V

def deficit (i j : Fin n) (E : Set Pair) (V : Configuration n) :=
  score E V - residual i j E V

theorem score_meas (h : MeasurableSet A₁) : Measurable (score (n := n) A₁) :=
  (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp (measurable_number _ h)

theorem residual_meas (h : MeasurableSet A₁) (i j : Fin n) :
    Measurable (residual i j A₁) :=
  (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp (measurable_number _ h)

theorem deficit_meas (h : MeasurableSet A₁) (i j : Fin n) :
    Measurable (deficit i j A₁) :=
  (score_meas h).sub (residual_meas h i j)

theorem score_bounds (E : Set Pair) (V : Configuration n) : score E V ∈ Icc 0 (n/2:ℝ) := by
  refine ⟨Nat.cast_nonneg _,?_⟩
  have he := twice_number Finset.univ E V
  rw [Finset.card_univ,Fintype.card_fin] at he
  rw [le_div_iff₀ two_pos,mul_comm,score]
  exact_mod_cast he

theorem deficit_bounds (i j : Fin n) (E : Set Pair) (V : Configuration n) :
    deficit i j E V ∈ Icc 0 2 := by
  let I : Finset (Fin n) := Finset.univ
  have hu : number ((I.erase i).erase j) E V ≤ number I E V :=
    number_mono (Finset.subset_univ _) fun _ _ _ _ _ => id
  have hl : number I E V ≤ number ((I.erase i).erase j) E V + 2 := by
    have := deletion I E V i
    have := deletion (I.erase i) E V j
    omega
  rw [deficit,score,residual,Set.mem_Icc,sub_nonneg,sub_le_iff_le_add']
  exact ⟨by exact_mod_cast hu,by exact_mod_cast hl⟩

theorem residual_eq (E : Set Pair) (h : ∀ k, k ≠ i → k ≠ j → V k = Ξ k) :
    residual i j E V = residual i j E Ξ := by
  unfold residual
  exact congrArg Nat.cast (number_eq (fun _ hk =>
    h _ (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1) E)

theorem deficit_swap (h : Symmetric A₁) (i j : Fin n) (V : Configuration n) :
    deficit i j A₁ (V ∘ Equiv.swap i j) = deficit i j A₁ V := by
  rw [deficit,deficit,score,score,number_relabel h,residual_eq (V := V ∘ Equiv.swap i j)
    (Ξ := V) A₁ (fun k hk hl => by simp [Equiv.swap_apply_of_ne_of_ne hk hl])]

end Matching

end FengWangKac.Boltzmann
