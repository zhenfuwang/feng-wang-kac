import FengWangKac.BoltzmannIncrementLimit

/-! # Removal of the angular regularization along a moving sequence of profiles -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

open Sums Higher HigherBernstein Bernstein
open scoped ContDiff

variable {P A B : Velocity → ℝ} {I J K : Word} {i j : Fin 3}
variable {n k : ℕ} {x : Spin} {L₀ K₀ Λ : ℝ}
variable {ρ : Measure ℝ} {δ : ℝ}

theorem regularCollision_limit {u : ℕ → Velocity → ℝ} {e : ℕ → ℝ}
    (hb : PowerAngles b β ν θ c C) (hγ : VerySoft γ) (hM : MaxwellBounds a Λ)
    (he : ∀ n, 0 < e n) (hz : Tendsto e atTop (𝓝 0))
    (hd : ∀ n, TestBound (u n) L) (hu : ∀ v, Tendsto (fun n => u n v) atTop (𝓝 (h v)))
    (v : Velocity) :
    Tendsto (fun n => regularCollision (regularAngles b ν θ (e n)) γ a (u n) v)
      atTop (𝓝 (profileCollision b γ a h v)) := by
  let F (n : ℕ) (s : ℝ) :=
    grazingTilt ν θ (e n) s * fixedIncrement γ (thermal a 0) (u n) (u n) v s
  have eq (n) : regularCollision (regularAngles b ν θ (e n)) γ a (u n) v =
      ∫ s, F n s ∂angleMeasure b := by
    letI := hb.finite (he n)
    exact (trilinear_eq hγ hM.base (hd n).sup (hd n).sup v).trans
      (regularAngles_integral (he n) _)
  simp_rw [eq]
  have hp := (angular_expected (b := b) le_rfl).scale (lowCost_nonneg a γ hM.base.pos.le L)
  have hm (n) : Measurable (F n) :=
    (grazingTilt_measurable _ _ _).mul (fixedIncrement_measurable _
      hM.base.smooth.continuous (hd n).smooth.continuous (hd n).smooth.continuous v)
  refine tendsto_integral_of_dominated_convergence _ (fun n => (hm n).aestronglyMeasurable)
    hp.integrable ?_ ?_
  · intro n
    filter_upwards [angular_range hb.folded le_rfl] with s hs
    unfold F
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (grazingTilt_pos (he n) _ _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (grazingTilt_le (he n) hb.exponent.1 _ _)).trans
      (fixedIncrement_low hγ hs hM.base (hd n) (hd n).sup v)
  have ht : Tendsto e atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz,Eventually.of_forall he⟩
  filter_upwards with s
  simpa only [Function.comp_def,one_mul] using ((grazingTilt_limit ν θ s).comp ht).mul
    (fixedIncrement_limit hγ hM.base (fun n => (hd n).sup) hu v s)

namespace LocalData.ApproxLimit

variable {D : LocalData b γ a f} (U : D.ApproxLimit)

theorem rhs_limit (ht : t ∈ Icc 0 D.T) (v : Velocity) :
    Tendsto (fun n => D.rhs (U.ε n) v t) atTop (𝓝 (profileCollision b γ a (U.H t) v)) :=
  regularCollision_limit D.power D.soft D.gaussian (fun n => (U.range n).1) U.zero
    (fun n => (D.path_cubic (U.range n) ht).test (I := []) (by simp)) (U.pointwise t ht) v

end LocalData.ApproxLimit

end FengWangKac.Boltzmann
