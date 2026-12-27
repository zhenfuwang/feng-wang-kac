import FengWangKac.BoltzmannCubicLimit

/-! # Convergence of the collision increment before the grazing-angle integral -/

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

def profileCollision (b : Angular) (γ a : ℝ) (h : Velocity → ℝ) (v : Velocity) :=
  ∫ s, fixedIncrement γ (thermal a 0) h h v s ∂angleMeasure b

theorem fixedIncrement_measurable (γ : ℝ) (hp : Continuous P) (ha : Continuous A)
    (hb : Continuous B) (v : Velocity) : Measurable (fixedIncrement γ P A B v) := by
  have hm : Measurable (fun z : ℝ × Spin => spinFlux P A B v z.1 z.2) :=
    (flux_continuous hp ha hb).measurable.comp (measurable_const.prodMk measurable_id)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem fixedIncrement_limit {u : ℕ → Velocity → ℝ}
    (hγ : VerySoft γ) (hP : FactorBounds P a Λ)
    (hb : ∀ n, SupBound (u n) L) (hu : ∀ v, Tendsto (fun n => u n v) atTop (𝓝 (h v)))
    (v : Velocity) (s : ℝ) :
    Tendsto (fun n => fixedIncrement γ P (u n) (u n) v s) atTop
      (𝓝 (fixedIncrement γ P h h v s)) := by
  have hm (n) : Measurable (spinFlux P (u n) (u n) v s) :=
    (flux_continuous hP.smooth.continuous (hb n).continuous (hb n).continuous).measurable.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  unfold fixedIncrement
  refine tendsto_integral_of_dominated_convergence _ (fun n => (hm n).aestronglyMeasurable)
    ((spinMajor_expected hγ hP.temperature v).integrable.const_mul (2*Λ*L^2)) ?_ ?_
  · intro n
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (flux_bound hP (hb n) (hb n) v s x)
  filter_upwards with x
  exact (((hu _).const_mul _).mul (hu _)).sub (((hu _).const_mul _).mul (hu _))

theorem regularAngles_integral (hε : 0 < ε) (F : ℝ → ℝ) :
    ∫ s, F s ∂regularAngles b ν θ ε =
      ∫ s, grazingTilt ν θ ε s * F s ∂angleMeasure b := by
  rw [regularAngles,integral_withDensity_eq_integral_toReal_smul
    (grazingTilt_measurable ν θ ε).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (grazingTilt_pos hε _ _ _).le,smul_eq_mul]

end FengWangKac.Boltzmann
