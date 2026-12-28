import FengWangKac.BoltzmannAppendixSpatialJets

/-! # Directional time derivatives of both normalized tensors -/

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

theorem second_coordinates (hc : ContDiff ℝ 2 f) (v ξ η : Velocity) :
    fderiv ℝ (fderiv ℝ f) v ξ η = ∑ i, ξ i * ∑ j, η j * partialD [i,j] f v := by
  let B := fderiv ℝ (fderiv ℝ f) v
  change B.flip η ξ = _
  rw [Sharp.Common.expansion]
  refine Finset.sum_congr rfl fun i _ => congrArg (ξ i * ·) ?_
  change B (basis i) η = _
  rw [Sharp.Common.expansion]
  exact Finset.sum_congr rfl fun j _ => congrArg (η j * ·)
    (second_eval hc v (basis i) (basis j))

theorem Evolves.first_direction (h : Evolves u q T) (ht : t ∈ Icc (0:ℝ) T)
    (v ξ : Velocity) : HasDerivWithinAt (fun r => fderiv ℝ (u r) v ξ)
      (fderiv ℝ (q t) v ξ) (Icc 0 T) t := by
  simp_rw [show ∀ g : Velocity → ℝ, fderiv ℝ g v ξ = ∑ i, ξ i * partialD [i] g v from
    fun g => Sharp.Common.expansion (fderiv ℝ g v) ξ]
  exact HasDerivWithinAt.fun_sum fun i _ => (h [i] (by simp) t ht v).const_mul _

theorem Evolves.second_direction (h : Evolves u q T) (ht : t ∈ Icc (0:ℝ) T)
    (hu : ∀ r ∈ Icc (0:ℝ) T, ContDiff ℝ 2 (u r)) (hq : ContDiff ℝ 2 (q t))
    (v ξ η : Velocity) :
    HasDerivWithinAt (fun r => fderiv ℝ (fderiv ℝ (u r)) v ξ η)
      (fderiv ℝ (fderiv ℝ (q t)) v ξ η) (Icc 0 T) t := by
  rw [second_coordinates hq]
  refine HasDerivWithinAt.congr_of_mem (f :=
    fun r => ∑ i, ξ i * ∑ j, η j * partialD [i,j] (u r) v) ?_
    (fun r hr => second_coordinates (hu _ hr) v ξ η) ht
  exact HasDerivWithinAt.fun_sum fun i _ =>
    (HasDerivWithinAt.fun_sum fun j _ => (h [i,j] (by simp) t ht v).const_mul _).const_mul _

theorem Orbit.smooth_velocity (h : Orbit b γ u T s) (ht : t ∈ Icc (0:ℝ) T) :
    ContDiff ℝ 2 (Q (full b γ) (u t) (u t)) := by
  letI := h.cutoff.angleFinite
  obtain ⟨_,_,_,hg⟩ := h.control
  obtain ⟨_,hp⟩ := maxwell_bounds (width_pos h.parameter)
  have he : Q (full b γ) (u t) (u t) = dressed (width s)
      (rhs (angleMeasure b) γ (width s) (normalized s u t) (normalized s u t)) := by
    funext v
    have hh := regularCollision_Q h.cutoff h.soft hp (hg.guard t ht).cap.sup v
    simp only [normalized,dressed_quotient h.parameter] at hh
    exact hh.symm
  rw [he]
  exact hp.base.smooth.mul (by simpa using (hg.velocity h.soft hp ht).smooth)

def slopeSpeed (f g : Velocity → ℝ) (v ξ : Velocity) :=
  (fderiv ℝ g v ξ - slope f v ξ * g v) / f v

def bendSpeed (f g : Velocity → ℝ) (v ξ η : Velocity) :=
  (fderiv ℝ (fderiv ℝ g) v ξ η - bend f v ξ η * g v) / f v

theorem Orbit.height_time (h : Orbit b γ u T s) (ht : t ∈ Icc (0:ℝ) T) (v : Velocity) :
    HasDerivWithinAt (fun r => height C s (u r) v) (-(Q (full b γ) (u t) (u t) v / u t v))
      (Icc 0 T) t :=
  ((h.equation.value ht v).log (h.positive ht v).ne').const_sub (level C s)

theorem Orbit.slope_time (h : Orbit b γ u T s) (ht : t ∈ Icc (0:ℝ) T) (v ξ : Velocity) :
    HasDerivWithinAt (fun r => slope (u r) v ξ)
      (slopeSpeed (u t) (Q (full b γ) (u t) (u t)) v ξ) (Icc 0 T) t := by
  have hp := (h.positive ht v).ne'
  simp only [slopeSpeed,slope,ContinuousLinearMap.smul_apply,smul_eq_mul,inv_mul_eq_div]
  convert (h.equation.first_direction ht v ξ).div (h.equation.value ht v) hp using 1
  dsimp only
  field_simp

theorem Orbit.bend_time (h : Orbit b γ u T s) (ht : t ∈ Icc (0:ℝ) T) (v ξ η : Velocity) :
    HasDerivWithinAt (fun r => bend (u r) v ξ η)
      (bendSpeed (u t) (Q (full b γ) (u t) (u t)) v ξ η) (Icc 0 T) t := by
  have hp := (h.positive ht v).ne'
  simp only [bendSpeed,bend,ContinuousLinearMap.smul_apply,smul_eq_mul,inv_mul_eq_div]
  convert (h.equation.second_direction ht (fun _ hr => h.smooth hr) (h.smooth_velocity ht) v ξ η).div
    (h.equation.value ht v) hp using 1
  dsimp only
  field_simp

end Regularized
end Appendix

end FengWangKac.Boltzmann
