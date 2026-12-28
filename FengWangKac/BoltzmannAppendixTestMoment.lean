import FengWangKac.BoltzmannAppendixGuardDatum

/-! # Differentiating polynomially integrable moments of the weighted profile -/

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

theorem Cap.moment (hf : Cap f K R) (v : Velocity) (ψ : Velocity → ℝ) :
    ‖ψ v * f v‖ ≤ K*R * ‖ψ v * tail 8 v‖ := by
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (tail_pos 8 v).le,
    Real.norm_eq_abs (f v),mul_left_comm (K*R)]
  exact mul_le_mul_of_nonneg_left (hf.tail_bound v) (norm_nonneg _)

theorem Cap.integrable (hf : Cap f K R) : Integrable f :=
  ((tail_int (by decide : 4 ≤ 8)).const_mul (K*R)).mono'
    hf.continuous.aestronglyMeasurable (ae_of_all _ fun v =>
      (Real.norm_eq_abs _).trans_le (hf.tail_bound v))

theorem Cap.test (hf : Cap f K R) (hm : Measurable ψ) (hi : Integrable (fun v => ψ v * tail 8 v)) :
    Integrable (fun v => ψ v * f v) :=
  (hi.norm.const_mul (K*R)).mono' (hm.mul hf.continuous.measurable).aestronglyMeasurable
    (ae_of_all _ fun v => hf.moment v ψ)

theorem Segment.moment_continuous (h : Segment ρ γ a u T K L R)
    (hm : Measurable ψ) (hi : Integrable (fun v => ψ v * tail 8 v)) :
    ContinuousOn (fun t => ∫ v, ψ v * u t v) (Icc 0 T) := by
  refine continuousOn_of_dominated
    (fun t ht => ((h.guard t ht).cap.test hm hi).aestronglyMeasurable)
    (fun t ht => ae_of_all _ fun v => (h.guard t ht).cap.moment v ψ)
    (hi.norm.const_mul (K*R)) ?_
  exact ae_of_all _ fun v t ht => continuousWithinAt_const.mul
    (h.equation.value ht v).continuousWithinAt

theorem Segment.mass_continuous (h : Segment ρ γ a u T K L R) :
    ContinuousOn (fun t => ∫ v, u t v) (Icc 0 T) := by
  simpa only [one_mul] using h.moment_continuous (ψ := fun _ => 1) measurable_const
    (by simpa only [one_mul] using tail_int (by decide : 4 ≤ 8))

variable [IsFiniteMeasure ρ]

theorem Segment.moment_derivative (h : Segment ρ γ a u T K L R)
    (hγ : VerySoft γ) (hp : MaxwellBounds a Λ)
    (hm : Measurable ψ) (hi : Integrable (fun v => ψ v * tail 8 v))
    (ht : t ∈ Ioo (0:ℝ) T) :
    HasDerivAt (fun r => ∫ v, ψ v * u r v)
      (∫ v, ψ v * rhs ρ γ a (u t) (u t) v) t := by
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp isOpen_Ioo t ht
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r v => ψ v * u r v) (F' := fun r v => ψ v * rhs ρ γ a (u r) (u r) v)
    (μ := volume) hε ?_ ((h.guard t ht').cap.test hm hi)
    ((h.velocity hγ hp ht').cap.test hm hi).aestronglyMeasurable ?_
    (hi.norm.const_mul (price ρ γ a Λ * K * K * R)) ?_).2
  · filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact ((h.guard s hs).cap.test hm hi).aestronglyMeasurable
  · filter_upwards with v s hs
    exact (h.velocity hγ hp (Ioo_subset_Icc_self (he hs))).cap.moment v ψ
  filter_upwards with v s hs
  exact ((h.equation.value (Ioo_subset_Icc_self (he hs)) v).hasDerivAt
    (Icc_mem_nhds (he hs).1 (he hs).2)).const_mul _

theorem Segment.mass_derivative (h : Segment ρ γ a u T K L R)
    (hγ : VerySoft γ) (hp : MaxwellBounds a Λ) (ht : t ∈ Ioo (0:ℝ) T) :
    HasDerivAt (fun r => ∫ v, u r v) (∫ v, rhs ρ γ a (u t) (u t) v) t := by
  simpa only [one_mul] using h.moment_derivative hγ hp (ψ := fun _ => 1) measurable_const
    (by simpa only [one_mul] using tail_int (by decide : 4 ≤ 8)) ht

end Regularized
end Appendix

end FengWangKac.Boltzmann
