import FengWangKac.BoltzmannAppendixInvariant
import FengWangKac.OrderedLogProduct

/-! # Returning the mixed derivative equations to physical variables -/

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

theorem Evolves.terms (he : Evolves u q T) (f : Velocity → ℝ)
    (ht : t ∈ Icc (0:ℝ) T) (v : Velocity)
    (l : List Split) (hl : ∀ p ∈ l, p.2.length ≤ 2) :
    HasDerivWithinAt (fun r => Ordered.terms f (u r) l v)
      (Ordered.terms f (q t) l v) (Icc 0 T) t := by
  induction l with
  | nil => exact hasDerivWithinAt_const _ _ _
  | cons p l ih =>
    exact ((he p.2 (hl p (by simp)) t ht v).const_mul (partialD p.1 f v)).add
      (ih fun p hp => hl p (List.mem_cons_of_mem _ hp))

theorem coordinate_jets (hf : ContDiff ℝ 2 f) : Ordered.Jets 2 f :=
  fun _ hi => word_differentiable (n := 2) (by simpa using hf) hi

theorem Evolves.multiply (he : Evolves u q T) (hf : ContDiff ℝ 2 f)
    (hu : ∀ t ∈ Icc (0:ℝ) T, ContDiff ℝ 2 (u t))
    (hq : ∀ t ∈ Icc (0:ℝ) T, ContDiff ℝ 2 (q t)) :
    Evolves (fun t v => f v * u t v) (fun t v => f v * q t v) T := by
  intro I hi t ht v
  have hl (p) (hp : p ∈ splits I) : p.2.length ≤ 2 := by
    have hs := (split_lengths hp).2
    omega
  have hd := ((he I hi t ht v).const_mul (f v)).add (he.terms f ht v (splits I) hl)
  dsimp only
  rw [Ordered.product (coordinate_jets hf) (coordinate_jets (hq t ht)) hi]
  refine hd.congr_of_mem (fun r hr => ?_) ht
  rw [Ordered.product (coordinate_jets hf) (coordinate_jets (hu r hr)) hi]
  rfl

theorem Segment.physical (h : Segment (angleMeasure b) γ a u T K L R)
    (hb : b.Cutoff) (hγ : VerySoft γ) (hp : MaxwellBounds a Λ) :
    Evolves (fun r => dressed a (u r))
      (fun r => Q (full b γ) (dressed a (u r)) (dressed a (u r))) T := by
  letI := hb.angleFinite
  have he := h.equation.multiply hp.base.smooth
    (fun r hr => by simpa using (h.guard r hr).smooth)
    (fun _ hr => by simpa using (h.velocity hγ hp hr).smooth)
  intro I hi t ht v
  have hh : Q (full b γ) (dressed a (u t)) (dressed a (u t)) =
      fun y => thermal a 0 y * rhs (angleMeasure b) γ a (u t) (u t) y :=
    funext fun y => (regularCollision_Q hb hγ hp (h.guard t ht).cap.sup y).symm
  dsimp only
  rw [hh]
  exact he I hi t ht v

end Regularized
end Appendix

end FengWangKac.Boltzmann
