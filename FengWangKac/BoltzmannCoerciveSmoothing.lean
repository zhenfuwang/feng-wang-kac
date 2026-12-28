import FengWangKac.BoltzmannCoerciveRegular

/-! # A locally Lipschitz reconstruction from the two collision rectangles -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t δ ε τ : ℝ}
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

def fiveMean : Operator :=
  average (LinearMap.id : Offset) - average ((LinearMap.id : Offset) + twist) +
    average (twist+shear) + average (twist+transverse) - average (twist+shear+transverse)

def reconstruct : Operator := mass⁻¹ • fiveMean

theorem reconstruct_regular (hc : 0 < c) (A : ℝ) : Regularizes c A reconstruct :=
  (((((average_regular id_change hc A).sub (average_regular id_twist_change hc A)).add
    (average_regular twist_shear_change hc A)).add (average_regular twist_transverse_change hc A)).sub
    (average_regular twist_sum_change hc A)).scale (inv_pos.mpr mass_pos)

theorem Trial.continuous (d : Trial c C a A g f r) :
    Continuous (reconstruct (signal r f g)) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  obtain ⟨_,_,hb⟩ := reconstruct_regular d.base.lower_pos A (1+‖v‖)
    (le_add_of_nonneg_right (norm_nonneg _))
  exact (hb d).continuousAt (lt_add_of_pos_left _ zero_lt_one)

theorem Trial.five_mean (d : Trial c C a A g f r) (v : Velocity) :
    Integrable (fun z => tent z * five (signal r f g) (v,z)) ∧
    (∫ z, tent z * five (signal r f g) (v,z)) = fiveMean (signal r f g) v := by
  have h₁ := trial_average_int id_change d v
  have h₂ := trial_average_int id_twist_change d v
  have h₃ := trial_average_int twist_shear_change d v
  have h₄ := trial_average_int twist_transverse_change d v
  have h₅ := trial_average_int twist_sum_change d v
  have ha := h₁.sub' h₂
  have hb := ha.add'' h₃
  have hc := hb.add'' h₄
  simp only [five,translate,mul_sub,mul_add,fiveMean,Pi.sub_apply,Pi.add_apply,average]
  exact ⟨hc.sub h₅,by
    rw [integral_sub hc h₅,integral_add hb h₄,integral_add ha h₃,integral_sub h₁ h₂]
    rfl⟩

end HardRelaxation

end FengWangKac.Boltzmann
