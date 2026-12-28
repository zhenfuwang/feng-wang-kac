import FengWangKac.BoltzmannLongIntegrated

/-! # Mass, momentum and energy conservation for every logarithmically controlled flow -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}

theorem momentum_test (w : Velocity) : QuadraticTest (fun v => ⟪v,w⟫_ℝ) ‖w‖ := by
  refine ⟨by fun_prop,norm_nonneg _,fun v => ?_⟩
  rw [Real.norm_eq_abs]
  refine (abs_real_inner_le_norm v w).trans ?_
  rw [mul_comm ‖w‖,linearEnergy]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖v‖-1)]) (norm_nonneg _)

theorem energy_test : QuadraticTest (fun v => ‖v‖^2) 1 := by
  refine ⟨by fun_prop,zero_le_one,fun v => ?_⟩
  rw [Real.norm_of_nonneg (sq_nonneg _),one_mul,linearEnergy]
  exact le_add_of_nonneg_left zero_le_one

theorem moments (hu : LogSolution b γ u T c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) (ht : t ∈ Icc (0:ℝ) T) :
    SameMoments (u t) (u 0) := by
  refine ⟨(hu.slice _ ht).density.mass.trans hu.initial.density.mass.symm,fun w => ?_,?_⟩
  · apply (momentum_test w).conserved hu hb hγ ht
    intro x
    rw [collisionChange,← inner_add_left,after,before,momentum,inner_add_left]
    ring
  apply energy_test.conserved hu hb hγ ht
  intro x
  have he := energy_outgoing x.1 x.2
  unfold energy at he
  rw [collisionChange,after,before,he]
  ring

theorem conserved_of_initial (hu : Regular b γ u) (hb : b.Folded) (hγ : VerySoft γ)
    (h : SameMoments (u 0) g) : Conserved u g := by
  intro t ht
  obtain ⟨_,_,_,_,_,hf⟩ := hu t ht
  have hh := moments hf hb hγ (right_mem_Icc.mpr ht)
  exact ⟨hh.mass.trans h.mass,fun w => (hh.momentum w).trans (h.momentum w),
    hh.energy.trans h.energy⟩

end LongTime

end FengWangKac.Boltzmann
