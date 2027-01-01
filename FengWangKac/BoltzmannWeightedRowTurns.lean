import FengWangKac.BoltzmannWeightedRowLimit

/-! # Optimizing the angular split with a translated Fisher bound -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

namespace WeightedRow
open Fisher.LocalCap
variable {ι : ℝ}

theorem bend_potential (H : S.Limit φ u) (ht : 0 ≤ t) (hi' : ι ≤ 1)
    (hA : A = -γ-2-ι) (hκ : 0 < κ) (he : A ≤ κ) (hu : κ ≤ 2*A)
    (hL : 0 < L)
    (hi : ∃ᶠ n in atTop, Expected volume
      (Nested.Endpoint.Polynomial.potential 0 (FisherAt (S.path (φ n) t)) w ι) K)
    (hp : Expected volume (potential (-2-ι-κ) (u t) w) (K*L^κ))
    (hs : FoldAngle s) :
    Expected (spinLaw γ) (bend (u t) w s)
      (splitPrice A κ K * L^A * s^(splitExponent A κ)) := by
  have hρ := splitRadius_pos hL hs.1 κ
  have hΛ := splitFactor_pos hL hs.1 A κ
  have hi := split H ht hi' hi hp (by linarith) (by linarith) hρ hs hΛ
  rw [show γ-(-2-ι-κ) = κ-A by linarith,show 2*γ+2+ι-(-2-ι-κ) = κ-2*A by linarith] at hi
  rw [← split_combine hL hs.1 hκ]
  exact hi

theorem potential_turns (H : S.Limit φ u) (ht : 0 ≤ t) (hi' : ι ≤ 1)
    (hb : PowerAngles b β ν₀ (π/2) l D)
    (hA : A = -γ-2-ι) (hκ : 0 < κ) (he : A ≤ κ) (hu : κ ≤ 2*A)
    (hν : ν₀ < splitExponent A κ) (hL : 0 < L)
    (hi : ∀ w, ∃ᶠ n in atTop, Expected volume
      (Nested.Endpoint.Polynomial.potential 0 (FisherAt (S.path (φ n) t)) w ι) K)
    (hp : PotentialBound (-2-ι-κ) (u t) (K*L^κ)) :
    Turns b γ (u t) (turnPrice b A κ K * L^A) := by
  intro w
  refine ⟨fun s => splitPrice A κ K * L^A * s^(splitExponent A κ),
    ⟨(hb.moment hν).const_mul _,?_⟩,?_⟩
  · rw [integral_const_mul,turnPrice]
    exact le_of_eq (by ring)
  exact (angleMeasure_range hb.folded).mono fun s hs =>
    bend_potential H ht hi' hA hκ he hu hL (hi w) (hp w) hs

end WeightedRow
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
