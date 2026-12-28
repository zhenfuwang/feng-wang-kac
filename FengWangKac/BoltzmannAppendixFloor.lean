import FengWangKac.BoltzmannAppendixPositive

/-! # Pointwise lower bounds and persistence of a positive polynomial tail -/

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

theorem lower_exponential (ht : t ∈ Icc (0:ℝ) T)
    (hd : ∀ r ∈ Icc (0:ℝ) T, HasDerivWithinAt H (J r) (Icc 0 T) r)
    (hl : ∀ r ∈ Icc (0:ℝ) T, -c*H r ≤ J r) :
    exp (-c*t) * H 0 ≤ H t := by
  have he (r) (hr : r ∈ Icc (0:ℝ) T) := exponential_derivative c (hd r hr)
  have hm : MonotoneOn (fun r => exp (c*r)*H r) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun r => exp (c*r) * (c*H r + J r)) (convex_Icc _ _)
      (fun r hr => (he r hr).continuousWithinAt)
      (fun r hr => (he r (interior_subset hr)).mono interior_subset) ?_
    intro r hr
    exact mul_nonneg (exp_pos _).le (by linarith only [hl r (interior_subset hr)])
  have hh := hm (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  rw [neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  simpa only [mul_zero,exp_zero,one_mul] using hh

variable [IsFiniteMeasure ρ]

theorem Segment.lower (h : Segment ρ γ a u T K L R) (hγ : VerySoft γ)
    (hp : MaxwellBounds a Λ) (hi : ∀ v, 0 ≤ u 0 v) (ht : t ∈ Icc (0:ℝ) T) (v : Velocity) :
    exp (-(K*frequency ρ γ a Λ)*t)*u 0 v ≤ u t v :=
  lower_exponential ht (fun _ hr => h.equation.value hr v)
    (fun _ hr => positive_rhs hγ hp (h.guard _ hr).cap.sup (h.nonnegative hγ hp hi hr) v)

theorem Segment.floor (h : Segment ρ γ a u T K L R) (hγ : VerySoft γ)
    (hp : MaxwellBounds a Λ) (hc : 0 < c) (hi : ∀ v, c*tail 8 v ≤ u 0 v) :
    ∃ d > 0, ∀ t ∈ Icc (0:ℝ) T, ∀ v, d*tail 8 v ≤ u t v := by
  have hn (v) := (mul_pos hc (tail_pos _ _)).le.trans (hi v)
  let B := K*frequency ρ γ a Λ
  have hb : 0 ≤ B := mul_nonneg h.amplitude.le (frequency_nonneg _ _ _ hp.base.pos.le)
  refine ⟨exp (-B*T)*c,mul_pos (exp_pos _) hc,fun t ht v => ?_⟩
  rw [mul_assoc]
  exact (mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.2 (neg_nonpos.mpr hb)))
    (hi v) (mul_pos hc (tail_pos _ _)).le (exp_pos _).le).trans (h.lower hγ hp hn ht v)

end Regularized
end Appendix

end FengWangKac.Boltzmann
