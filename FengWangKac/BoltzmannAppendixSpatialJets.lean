import FengWangKac.BoltzmannAppendixDirections

/-! # Joint continuity of the normalized spatial derivatives on closed time intervals -/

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

def JointJet (u : ℝ → Velocity → ℝ) (T : ℝ) : Prop :=
  ∀ I : Word, I.length ≤ 2 → ContinuousOn (fun z : ℝ × Velocity => partialD I (u z.1) z.2)
      (Icc 0 T ×ˢ (univ : Set Velocity))

theorem JointJet.terms (h : JointJet u T) (hf : ContDiff ℝ 2 f)
    (l : List Split) (hl : ∀ p ∈ l, p.1.length + p.2.length ≤ 2) :
    ContinuousOn (fun z : ℝ × Velocity => Ordered.terms f (u z.1) l z.2)
      (Icc 0 T ×ˢ (univ : Set Velocity)) := by
  induction l with
  | nil => exact continuousOn_const
  | cons p l ih =>
    have hp := hl p (by simp)
    have he := word_continuous (n := 2) (I := p.1) (f := f) (by simpa using hf)
      (by omega)
    exact ((he.comp continuous_snd).continuousOn.mul (h p.2 (by omega))).add
      (ih fun p hp => hl p (List.mem_cons_of_mem _ hp))

theorem JointJet.mul (h : JointJet u T) (hf : ContDiff ℝ 2 f)
    (hu : ∀ t ∈ Icc (0:ℝ) T, ContDiff ℝ 2 (u t)) :
    JointJet (fun t v => f v * u t v) T := by
  intro I hi
  have he := h.terms hf (splits I) fun p hp => (split_lengths hp).2.le.trans hi
  refine (((hf.continuous.comp continuous_snd).continuousOn.mul (h I hi)).add he).congr ?_
  intro z hz
  exact congrFun (Ordered.product (coordinate_jets hf) (coordinate_jets (hu _ hz.1)) hi) z.2

namespace Orbit

theorem joint_jet (h : Orbit b γ u T s) : JointJet u T := by
  letI := h.cutoff.angleFinite
  obtain ⟨_,_,_,hg⟩ := h.control
  obtain ⟨_,hp⟩ := maxwell_bounds (width_pos h.parameter)
  have hn : JointJet (normalized s u) T := fun _ hi => hg.joint_word h.soft hp hi
  have he := hn.mul hp.base.smooth (fun t ht => by simpa using (hg.guard t ht).smooth)
  change JointJet (fun t => dressed (width s) (normalized s u t)) T at he
  rwa [recover h.parameter] at he

theorem joint_slope (h : Orbit b γ u T s) :
    ContinuousOn (fun z : ℝ × Velocity => slope (u z.1) z.2)
      (Icc 0 T ×ˢ (univ : Set Velocity)) := by
  have hd : ContinuousOn (fun z : ℝ × Velocity => fderiv ℝ (u z.1) z.2)
      (Icc 0 T ×ˢ (univ : Set Velocity)) :=
    continuousOn_coordinates fun i => h.joint_jet [i] (by simp)
  exact (h.joint.inv₀ fun z hz => (h.positive hz.1 z.2).ne').smul hd

theorem joint_bend (h : Orbit b γ u T s) :
    ContinuousOn (fun z : ℝ × Velocity => bend (u z.1) z.2)
      (Icc 0 T ×ˢ (univ : Set Velocity)) := by
  have hd : ContinuousOn (fun z : ℝ × Velocity => fderiv ℝ (fderiv ℝ (u z.1)) z.2)
      (Icc 0 T ×ˢ (univ : Set Velocity)) := by
    refine continuousOn_coordinates fun i => continuousOn_coordinates fun j => ?_
    exact (h.joint_jet [i,j] (by simp)).congr fun z hz =>
      second_eval (h.smooth hz.1) z.2 (basis i) (basis j)
  exact (h.joint.inv₀ fun z hz => (h.positive hz.1 z.2).ne').smul hd

theorem joint_height (h : Orbit b γ u T s) (C : ℝ) :
    ContinuousOn (fun z : ℝ × Velocity => height C s (u z.1) z.2)
      (Icc 0 T ×ˢ (univ : Set Velocity)) :=
  continuousOn_const.sub (h.joint.log fun z hz => (h.positive hz.1 z.2).ne')

end Orbit

end Regularized
end Appendix

end FengWangKac.Boltzmann
