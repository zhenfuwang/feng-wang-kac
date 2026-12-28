import FengWangKac.BoltzmannAppendixRoughDatum

/-! # Joint continuity, pointwise evolution and angular domination -/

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

theorem second_mono {b₀ : Angular} (hb : angleMeasure b ≤ angleMeasure b₀) :
    b.betaTwo ≤ b₀.betaTwo := by
  apply (ENNReal.ofReal_le_ofReal_iff b₀.second_pos.le).mp
  rw [← angleMeasure_second,← angleMeasure_second]
  exact lintegral_mono' hb le_rfl

namespace Orbit

theorem normalized_joint (h : Orbit b γ u T s) :
    ContinuousOn (Function.uncurry (normalized s u)) (Icc 0 T ×ˢ (univ : Set Velocity)) := by
  letI := h.cutoff.angleFinite
  obtain ⟨_,_,_,hg⟩ := h.control
  obtain ⟨_,hp⟩ := maxwell_bounds (width_pos h.parameter)
  exact hg.joint h.soft hp

theorem joint (h : Orbit b γ u T s) :
    ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ (univ : Set Velocity)) := by
  have hh := (show Continuous (fun z : ℝ × Velocity => thermal (width s) 0 z.2) by
    unfold thermal bell
    fun_prop).continuousOn.mul h.normalized_joint
  change ContinuousOn (Function.uncurry (fun t => dressed (width s) (normalized s u t))) _ at hh
  rwa [recover h.parameter] at hh

theorem profile_joint (h : Orbit b γ u T s) :
    ContinuousOn (fun z : ℝ × Velocity => profile s (u z.1) z.2)
      (Icc 0 T ×ˢ (univ : Set Velocity)) :=
  (show Continuous (fun z : ℝ × Velocity => exp (s*‖z.2‖^2)) by fun_prop).continuousOn.mul h.joint

theorem derivative (h : Orbit b γ u T s) (ht : t ∈ Icc (0:ℝ) T) (v : Velocity) :
    HasDerivWithinAt (fun r => u r v) (Decay.collision (full b γ) (u t) (u t) v)
      (Icc 0 T) t := by
  rw [← h.collision ht]
  exact h.equation.value ht v

theorem profile_pos (h : Orbit b γ u T s) (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) (v : Velocity) :
    0 < profile s (u t) v := mul_pos (exp_pos _) (h.positive ht v)

theorem profile_derivative (h : Orbit b γ u T s) (ht : t ∈ Icc (0:ℝ) T) (v : Velocity) :
    HasDerivWithinAt (fun r => profile s (u r) v)
      (profile s (Q (full b γ) (u t) (u t)) v) (Icc 0 T) t :=
  (h.equation.value ht v).const_mul _

end Orbit

end Regularized
end Appendix

end FengWangKac.Boltzmann
