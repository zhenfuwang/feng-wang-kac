import FengWangKac.BoltzmannSoftOperatorLimit

/-! # Equality of the fixed-angle and reflected formulations of the noncutoff operator -/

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

theorem full_tilted (b : Angular) (θ γ : ℝ) (hν : 0 < ν) (hε : 0 < ε) (z : Event) :
    full (tilted b θ hν hε) γ z =
      full b γ z * grazingTilt ν θ ε (arccos (cosine z.1 z.2)) := by
  rcases z with ⟨p,σ⟩
  by_cases hp : speed p = 0
  · simp [full,isotropic,hp]
  rw [full_eq hp,full_eq hp,mul_assoc]
  rfl

theorem softQ_profile (hb : PowerAngles b β ν θ c C) (hγ : VerySoft γ)
    (hM : MaxwellBounds a Λ) (hh : TestBound h L) (hf : RegularSlice (dressed a h) a m L)
    (v : Velocity) :
    softQ b γ (dressed a h) v = thermal a 0 v * profileCollision b γ a h v := by
  let e (n : ℕ) : ℝ := 1/(n+1:ℝ)
  have he (n) : 0 < e n := by unfold e; positivity
  have hz : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto e atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz,Eventually.of_forall he⟩
  let W (n) := full (tilted b θ hb.exponent.1 (he n)) γ
  have hw (n z) : W n z ≤ full b γ z := by
    unfold W
    rw [full_tilted]
    exact mul_le_of_le_one_right ((full b γ).nonneg _) (grazingTilt_le (he n) hb.exponent.1 _ _)
  have hl (z) : Tendsto (fun n => W n z) atTop (𝓝 (full b γ z)) := by
    simp only [W,full_tilted]
    simpa only [Function.comp_def,mul_one] using
      ((grazingTilt_limit ν θ (arccos (cosine z.1 z.2))).comp ht).const_mul (full b γ z)
  have ha := (hf.projection_limit hb.folded hγ hw hl v).mul_const (dressed a h v)
  have hp := (regularCollision_limit hb hγ hM he hz (fun _ => hh)
    (h := h) (fun _ => tendsto_const_nhds) v).const_mul (thermal a 0 v)
  refine tendsto_nhds_unique_of_eventuallyEq ha hp (Eventually.of_forall fun n => ?_)
  change softQ (tilted b θ hb.exponent.1 (he n)) γ (dressed a h) v = _
  rw [softQ_cutoff (hb.tilted_cutoff (he n)) hf.density hf.continuous,
    ← regularCollision_Q (hb.tilted_cutoff (he n)) hγ hM hh.sup,tilted_angles]

end FengWangKac.Boltzmann
