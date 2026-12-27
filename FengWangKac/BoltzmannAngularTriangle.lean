import FengWangKac.BoltzmannGrazingBudget

/-! # Exchange the arc-length and scattering-angle integrals -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R D m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

variable {ρ : Measure ℝ} {F : ℝ → ℝ}

def arcIntegral (F : ℝ → ℝ) (t : ℝ) := ∫ s in Ioc 0 t, F s

def weightedTail (ρ : Measure ℝ) (θ : ℝ) (F : ℝ → ℝ) (s : ℝ) :=
  ρ.real (Ioc s θ) * F s

theorem angular_triangle (ρ : Measure ℝ) [IsFiniteMeasure ρ] (θ : ℝ)
    (hF : IntegrableOn F (Ioc 0 θ)) :
    IntegrableOn (arcIntegral F) (Ioc 0 θ) ρ ∧
    IntegrableOn (weightedTail ρ θ F) (Ioc 0 θ) ∧
    (∫ t in Ioc 0 θ, arcIntegral F t ∂ρ) = ∫ s in Ioc 0 θ, weightedTail ρ θ F s := by
  let G (t s : ℝ) := if s < t then F s else 0
  have hG : Integrable (Function.uncurry G)
      ((ρ.restrict (Ioc 0 θ)).prod (volume.restrict (Ioc 0 θ))) := by
    have he : Function.uncurry G =
        {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p => F p.2) := by
      funext x
      simp [Function.uncurry,G,indicator]
    rw [he]
    exact (hF.comp_snd _).indicator (measurableSet_lt measurable_snd measurable_fst)
  have ht : (fun t => ∫ s in Ioc 0 θ, G t s) =ᵐ[ρ.restrict (Ioc 0 θ)] arcIntegral F := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have he : G t = (Iio t).indicator F := by funext s; simp [G,indicator]
    have hs : Iio t ∩ Ioc (0:ℝ) θ = Ioo 0 t := by
      ext s
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.le.trans ht.2⟩⟩
    rw [he,integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
      hs,Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    rfl
  have hs : (fun s => ∫ t in Ioc 0 θ, G t s ∂ρ) =ᵐ[volume.restrict (Ioc 0 θ)]
      weightedTail ρ θ F := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have he : (fun t => G t s) = (Ioi s).indicator (fun _ => F s) := by
      funext t
      simp [G,indicator]
    have ht : Ioi s ∩ Ioc (0:ℝ) θ = Ioc s θ := by
      ext t
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hs.1.trans h.1,h.2⟩⟩
    rw [he,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      ht,setIntegral_const,smul_eq_mul]
    rfl
  exact ⟨hG.integral_prod_left.congr ht,hG.integral_prod_right.congr hs,
    (integral_congr_ae ht.symm).trans ((integral_integral_swap hG).trans (integral_congr_ae hs))⟩

end FengWangKac.Boltzmann
