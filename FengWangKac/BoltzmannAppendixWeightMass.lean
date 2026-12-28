import FengWangKac.BoltzmannAppendixWeightAverage

/-! # Differential inequality for the total mass of the Gaussian quotient -/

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

def weightedMass (s : ℝ) (f : Velocity → ℝ) := ∫ v, profile s f v

theorem weightedMass_eq (hs : 0 < s) (u : ℝ → Velocity → ℝ) (t : ℝ) :
    weightedMass s (u t) = unitScale s * ∫ v, normalized s u t v := by
  unfold weightedMass
  simp only [normalized,quotient,integral_const_mul,mul_inv_cancel_left₀ (unitScale_pos hs).ne']

theorem Orbit.mass_continuous (h : Orbit b γ u T s) :
    ContinuousOn (fun t => weightedMass s (u t)) (Icc (0:ℝ) T) := by
  obtain ⟨_,_,_,hg⟩ := h.control
  simp_rw [weightedMass_eq h.parameter u]
  exact continuousOn_const.mul hg.mass_continuous

theorem Orbit.mass_derivative (h : Orbit b γ u T s) (ht : t ∈ Ioo (0:ℝ) T) :
    HasDerivAt (fun r => weightedMass s (u r))
      (weightedMass s (Q (full b γ) (u t) (u t))) t := by
  letI := h.cutoff.angleFinite
  obtain ⟨_,_,_,hg⟩ := h.control
  obtain ⟨_,hp⟩ := maxwell_bounds (width_pos h.parameter)
  have he : Q (full b γ) (u t) (u t) = dressed (width s)
      (rhs (angleMeasure b) γ (width s) (normalized s u t) (normalized s u t)) := by
    funext v
    have hh := regularCollision_Q h.cutoff h.soft hp
      (hg.guard t (Ioo_subset_Icc_self ht)).cap.sup v
    simp only [normalized,dressed_quotient h.parameter] at hh
    exact hh.symm
  simp_rw [weightedMass_eq h.parameter u]
  rw [he,weightedMass,profile_dressed h.parameter,integral_const_mul]
  exact (hg.mass_derivative h.soft hp ht).const_mul _

theorem Orbit.mass_bound {b₀ : Angular} (h : Orbit b γ u T s) (hb : b.Folded)
    (hdom : angleMeasure b ≤ angleMeasure b₀) (ht : t ∈ Icc (0:ℝ) T)
    (hk : ∀ v, profile s (u t) v ≤ K) :
    weightedMass s (Q (full b γ) (u t) (u t)) ≤
      weightedMass s (u t) * (massPrice s * momentCost γ K (weightedMass s (u t)) * b₀.betaTwo) := by
  have hh := h.profile_input ht hk
  have hi := (weighted_reversal (incoming_product_int hh h.soft h.cutoff) h.parameter.le).2.1
  unfold weightedMass
  rw [profile_integral hh h.parameter.le h.soft h.cutoff]
  exact dual_bound hh h.parameter.le h.soft hb hdom hi

end Regularized
end Appendix

end FengWangKac.Boltzmann
