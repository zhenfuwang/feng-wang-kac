import FengWangKac.LandauCutInteriorPair

/-! # Parabolic boundary values and time derivatives of the localized energy -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Cut

open Walk
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {ι : Type*} [Fintype ι]

theorem blend_support (hr : 0 < r) (n : ℕ) (d t : ℝ) (f : Velocity → ℝ) :
    Supported (blend n r d t f) (2*r) := by
  intro x hx
  have hz := cutoff_zero hr hx
  simp [blend,top_contact hz,hz]

theorem blend_initial (hr : 0 < r) (hd : 0 < d) (hp : LocalDecay (8*r) n m₀ M f)
    (x : Velocity) : blend n r d 0 f x ≤ d * (3^n * M^2) * weight (m₀+m₀) x := by
  rcases le_or_gt ‖x‖ (2*r) with hx|hx
  · rw [blend,zero_mul,zero_add,mul_assoc d (3^n*M^2)]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (square_nonneg n f x) (bernsteinCutoff_range r x).2).trans
        (hp.square (by linarith))) hd.le
  rw [blend_support hr _ _ _ _ x hx]
  have := weight_pos (m₀+m₀) x
  positivity

theorem Solution.blend_joint (hu : Solution ε R B T f u τ)
    (hs : 0 ≤ s) (n : ℕ) (r d : ℝ) :
    ContinuousOn (fun z : ℝ × Velocity => blend n r d (z.1-s) (u z.1) z.2)
      (Icc s τ ×ˢ univ) := by
  have h := hu.spatial.mono (Icc_subset_Icc hs le_rfl)
  refine ContinuousOn.add (ContinuousOn.mul (by fun_prop)
    (ContinuousOn.mul ?_ (h.square (n+1)).continuous)) (ContinuousOn.mul continuousOn_const
      (ContinuousOn.mul ?_ (h.square n).continuous))
  · exact ((top_smooth r).continuous.comp continuous_snd).continuousOn
  · exact ((bernsteinCutoff_smooth r).continuous.comp continuous_snd).continuousOn

theorem Solution.blend_time (hu : Solution ε R B T f u τ) (hs : 0 ≤ s) (ht : t ∈ Icc s τ)
    (n : ℕ) (r d : ℝ) (x : Velocity) :
    HasDerivWithinAt (fun b => blend n r d (b-s) (u b) x)
      (blendRate n r d (t-s) (u t) (rhs ε R (u t)) x) (Icc s τ) t := by
  have hi : Icc s τ ⊆ Icc 0 τ := Icc_subset_Icc hs le_rfl
  have hh (j) := (hu.square_time (hi ht) j x).mono hi
  have ht' : HasDerivWithinAt (fun b => b-s) 1 (Icc s τ) t :=
    ((hasDerivAt_id' t).sub_const s).hasDerivWithinAt
  simpa only [one_mul,blend,blendRate] using
    (ht'.mul ((hh (n+1)).const_mul (topCutoff r x))).add
      (((hh n).const_mul (bernsteinCutoff r x)).const_mul d)

end Cut

end Landau

end FengWangKac
