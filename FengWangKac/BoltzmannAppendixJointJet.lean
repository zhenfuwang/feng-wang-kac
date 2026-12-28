import FengWangKac.BoltzmannAppendixContinue
import FengWangKac.BoltzmannDecayMinimum

/-! # Joint continuity of all spatial derivatives through order two -/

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

theorem joint_of_time (hc : ∀ t ∈ Icc (0:ℝ) T, Continuous (u t))
    (hd : ∀ t ∈ Icc (0:ℝ) T, ∀ v, HasDerivWithinAt (fun r => u r v) (q t v) (Icc 0 T) t)
    (hb : ∀ t ∈ Icc (0:ℝ) T, ∀ v, |q t v| ≤ M) :
    ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set Velocity)) := by
  intro p hp
  have hh : Continuous (fun z : ℝ × Velocity =>
      M * |z.1-p.1| + |u p.1 z.2 - u p.1 p.2|) :=
    (continuous_const.mul (continuous_fst.sub continuous_const).abs).add
      (((hc _ hp.1).comp continuous_snd).sub continuous_const).abs
  have he := hh.continuousWithinAt (x := p)
    (s := Icc 0 T ×ˢ (univ : Set Velocity)) |>.tendsto
  simp only [sub_self,abs_zero,mul_zero,add_zero] at he
  rw [ContinuousWithinAt,tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hi := time_bound hp.1 hz.1 (fun t ht => hd t ht z.2) (fun t ht => hb t ht z.2)
  rw [Real.norm_eq_abs]
  exact (abs_sub_le (u z.1 z.2) (u p.1 z.2) (u p.1 p.2)).trans (add_le_add hi le_rfl)

variable [IsFiniteMeasure ρ]

theorem Segment.joint_word (h : Segment ρ γ a u T K L R) (hγ : VerySoft γ)
    (hp : MaxwellBounds a Λ) (hi : I.length ≤ 2) :
    ContinuousOn (fun z : ℝ × Velocity => partialD I (u z.1) z.2)
      (Icc 0 T ×ˢ (univ : Set Velocity)) := by
  exact joint_of_time (u := fun t => partialD I (u t))
    (fun t ht => word_continuous (h.guard t ht).smooth hi) (h.equation I hi)
    (fun _ ht => ((h.velocity hγ hp ht).word (I := I) (k₀ := 0) hi).cap.sup.bound)

theorem Segment.joint (h : Segment ρ γ a u T K L R) (hγ : VerySoft γ)
    (hp : MaxwellBounds a Λ) :
    ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set Velocity)) :=
  h.joint_word (I := []) hγ hp (by simp)

end Regularized
end Appendix

end FengWangKac.Boltzmann
