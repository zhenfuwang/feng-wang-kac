import FengWangKac.BoltzmannAppendixAnalyticFlow
import FengWangKac.BoltzmannTermRule

/-! # Mixed time and velocity derivatives of the convergent expansion -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}

theorem Guard.lower (h : Guard n f K L R) (hk : k₀ ≤ n) : Guard k₀ f K L R := by
  induction hk with
  | refl => exact h
  | step _ ih => exact ih h.truncate

theorem Guard.word (h : Guard n f K L R) (hi : I.length + k₀ ≤ n) :
    Guard k₀ (partialD I f) (K * L^I.length) L R := by
  induction I generalizing k₀ with
  | nil => simpa using h.lower (show k₀ ≤ n by simpa using hi)
  | cons i I ih =>
    simp only [List.length_cons] at hi
    rw [HigherBernstein.cons,List.length_cons,pow_succ,← mul_assoc]
    exact (ih (k₀ := k₀+1) (by omega)).direction i

theorem word_tsum {A₀ : ℕ → ℝ} (hs : Summable A₀)
    (hf : ∀ i, Guard n (seq i) (A₀ i) L R) (hi : I.length ≤ n) :
    partialD I (fun v => ∑' i, seq i v) = fun v => ∑' i, partialD I (seq i) v := by
  induction I with
  | nil => rfl
  | cons j I ih =>
    simp only [List.length_cons] at hi
    rw [HigherBernstein.cons,ih (by omega)]
    exact direction_tsum (hs.mul_right (L^I.length))
      (fun i => (hf i).word (I := I) (k₀ := 1) hi) (basis j)

namespace Major

theorem word (h : Major n seq K A L R) (hi : I.length ≤ n) :
    Major 0 (fun i => partialD I (seq i)) (K*L^I.length) A L R := by
  have hl := zero_lt_one.trans_le h.scale
  refine ⟨mul_pos h.amplitude (pow_pos hl _),h.growth,h.scale,fun i => ?_⟩
  rw [mul_right_comm K]
  exact (h.bound i).word (by simpa using hi)

theorem spatial (h : Major n seq K A L R) (hi : I.length ≤ n) (ht : |t| * A < 1) :
    partialD I (series seq t) = series (fun i => partialD I (seq i)) t := by
  have hs := (summable_geometric_of_lt_one (mul_nonneg (abs_nonneg _) h.growth.le) ht).mul_left K
  refine (word_tsum hs (h.term (t := t) le_rfl) hi).trans ?_
  funext v
  exact tsum_congr fun i => congrFun (word_scale (h.bound i).smooth hi (t^i)) v

theorem spatial_derived (h : Major n seq K A L R) (hi : I.length ≤ n) (ht : |t| * A < 1) :
    partialD I (series (derived seq) t) = series (derived (fun i => partialD I (seq i))) t := by
  have hs := differentiated_geometric (mul_nonneg (abs_nonneg _) h.growth.le) ht (K*A)
  refine (word_tsum hs (h.derived_term (t := t) le_rfl) hi).trans ?_
  funext v
  refine tsum_congr fun i => ?_
  have he := ((h.bound (i+1)).scale ((i:ℝ)+1)).smooth
  unfold derived
  rw [word_scale he hi,word_scale (h.bound (i+1)).smooth hi]

theorem mixed (h : Major n seq K A L R) (hi : I.length ≤ n) (ht : |t| * A < 1)
    (v : Velocity) :
    HasDerivAt (fun r => partialD I (series seq r) v)
      (partialD I (series (derived seq) t) v) t := by
  rw [h.spatial_derived hi ht]
  refine ((h.word hi).time ht v).congr_of_eventuallyEq ?_
  have hc : Continuous (fun y : ℝ => |y| * A) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds ht)] with y hy
  exact congrFun (h.spatial hi hy) v

end Major

end Regularized
end Appendix

end FengWangKac.Boltzmann
