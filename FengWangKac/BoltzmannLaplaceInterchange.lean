import FengWangKac.BoltzmannLaplaceFlux

/-! # Intertwining the particle generator and the Laplace transform -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p q : Pair} {σ τ : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}

theorem Sector.restrict_step (hs : Sector S R) (hv : V ∈ S) (W : Rate)
    (i j : Fin n) (G : Configuration n → ℝ) :
    step W i j (S.indicator G) V = step W i j G V := by
  simp only [step,indicator_of_mem hv,
    fun σ => indicator_of_mem ((hs.invariant V i j σ).mpr hv) G]

theorem SectorLaw.flux_angular (hx : SectorLaw S x) (hs : Sector S R)
    (hW : IsMaxwell W g) (i j : Fin n) (Ξ : Configuration n) :
    (fun V => ∫ σ, dualFlux W i j Ξ x (V,σ) ∂surface) =ᵐ[volume]
      fun V => x V * step W i j (S.indicator (laplaceTest Ξ)) V := by
  filter_upwards [hx.support] with V hv
  simp only [dualFlux,integral_const_mul]
  by_cases hz : x V = 0
  · rw [hz,zero_mul,zero_mul]
  rw [hs.restrict_step (hv hz)]
  have he : step W i j (laplaceTest Ξ) V = step W i j (laplaceTest V) Ξ :=
    hW.step_dual _ _ V Ξ exp
  rw [he]
  simp only [step,laplace_comm Ξ V,fun σ => laplace_comm (collide i j Ξ σ) V]

theorem SectorLaw.flux_velocity (hx : SectorLaw S x) (hs : Sector S R)
    (W : Rate) (i j : Fin n) (Ξ : Configuration n) (σ : Direction) :
    (∫ V, dualFlux W i j Ξ x (V,σ)) =
      W (extract i j Ξ,σ) * (laplaceMean x (collide i j Ξ σ) - laplaceMean x Ξ) := by
  simp only [dualFlux,mul_left_comm (x _) (W _),integral_const_mul,mul_sub (x _)]
  rw [integral_sub (hx.laplace_integrable hs _) (hx.laplace_integrable hs _)]
  rfl

theorem SectorLaw.laplace_step (hx : SectorLaw S x) (hs : Sector S R)
    (hW : IsMaxwell W g) (hw : W.pair.Bounded L) (i j : Fin n) (Ξ : Configuration n) :
    (∫ V, x V * step W i j (S.indicator (laplaceTest Ξ)) V) =
      step W i j (laplaceMean x) Ξ := by
  have hi := hx.dualFlux_finite hs hw i j Ξ
  rw [← integral_congr_ae (hx.flux_angular hs hW i j Ξ),← integral_prod _ hi,
    integral_prod_symm _ hi]
  simp only [hx.flux_velocity hs,step]

theorem SectorLaw.laplace_master (hx : SectorLaw S x) (hs : Sector S R)
    (hW : IsMaxwell W g) (hw : W.pair.Bounded L) (Ξ : Configuration n) :
    expectation x (master W (S.indicator (laplaceTest Ξ))) =
      master W (laplaceMean x) Ξ := by
  have hm := ((continuous_laplaceTest Ξ).measurable.indicator hs.measurable).aestronglyMeasurable
    (μ := volume)
  rw [expectation,pairing_formula W _ _ (fun i j h =>
    step_test_integrable hw hx.integrable hm (hs.laplace_indicator Ξ) h)]
  simp only [hx.laplace_step hs hW hw,master]

end FengWangKac.Boltzmann
