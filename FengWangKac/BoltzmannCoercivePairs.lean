import FengWangKac.BoltzmannCoerciveInvertible

/-! # Nonsingular pair substitutions for perpendicular offsets -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Q Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}
open Metric
variable {U₀ : Orthogonal} {T₀ T₁ T₂ : Velocity → Velocity} {w' v' z'v : Velocity}
variable {κ : Velocity → ℝ} {φ : ℕ → ℕ} {μ' : Measure Pair}

def positions (S T : Offset) (p : Pair) : Pair :=
  (p.1 + S p.2, p.1 + T p.2)

theorem positions_change (S T : Offset) (h : ∀ z, S z = T z → z = 0) :
    Change (positions S T) := by
  refine change_of_linear _ ?_ ?_ ?_
  · intro p q
    apply Prod.ext <;> simp only [positions,Prod.fst_add,Prod.snd_add,map_add] <;> abel
  · intro r p
    apply Prod.ext <;> simp [positions,smul_add]
  rintro ⟨v,z⟩ he
  have hv : v + S z = 0 := congrArg Prod.fst he
  have hz : v + T z = 0 := congrArg Prod.snd he
  have hx := h z (add_left_cancel (hv.trans hz.symm))
  subst z
  simp at hv
  exact Prod.ext hv rfl

structure Rectangle (P Q : Offset) : Prop where
  first : Change P
  perpendicular : ∀ z, ⟪P z,Q z⟫_ℝ = 0

theorem Rectangle.eq_zero {P Q : Offset} (h : Rectangle P Q)
    {z : Velocity} (hz : P z = Q z ∨ P z = -(Q z)) : z = 0 := by
  have he := h.perpendicular z
  have hp : P z = 0 := by
    rcases hz with h₀|h₀
    · rw [← h₀] at he
      exact (inner_self_eq_zero (𝕜 := ℝ)).mp he
    have hx : Q z = - P z := by rw [h₀,neg_neg]
    rw [hx,inner_neg_right,neg_eq_zero] at he
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp he
  obtain ⟨e,he'⟩ := h.first
  exact e.injective (by rw [← he',hp,map_zero])

theorem Rectangle.incoming_change {P Q : Offset} (h : Rectangle P Q) (S : Offset) :
    Change (positions S (S+P+Q)) := by
  refine positions_change _ _ fun z hz => h.eq_zero (Or.inr ?_)
  rw [LinearMap.add_apply,LinearMap.add_apply] at hz
  rw [add_assoc] at hz
  exact eq_neg_of_add_eq_zero_left (add_left_cancel (hz.symm.trans (add_zero _).symm))

theorem Rectangle.outgoing_change {P Q : Offset} (h : Rectangle P Q) (S : Offset) :
    Change (positions (S+P) (S+Q)) := by
  refine positions_change _ _ fun z hz => h.eq_zero (Or.inl ?_)
  rw [LinearMap.add_apply,LinearMap.add_apply] at hz
  exact add_left_cancel hz

end HardRelaxation

end FengWangKac.Boltzmann
