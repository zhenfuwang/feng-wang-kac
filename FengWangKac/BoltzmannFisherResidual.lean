import FengWangKac.BoltzmannFisherSecant

/-! # The weighted residual of the backward difference tends to zero -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Fisher
namespace Approximation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}

theorem residual (hu : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (ht : t ∈ Ioc 0 T) :
    Tendsto (fun s => defect b γ (u t) (u s) (t-s)⁻¹) (𝓝[<] t) (𝓝 0) := by
  have ha := hu.initial.bounds.decay
  have hm := energy_bell (half_pos (half_pos ha)) (fluxConstant L C a b)
  have he : Tendsto
      (fun s => ∫ v, linearEnergy v * |error b γ (u t) (u s) (t-s)⁻¹ v|)
      (𝓝[<] t) (𝓝 (∫ _ : Velocity, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (hm.const_mul 2)
      (ae_of_all _ fun v => ?_)
    · filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
      exact (error_int (hu.slice t (Ioc_subset_Icc_self ht))
        (hu.slice s ⟨hs.1.le,hs.2.le.trans ht.2⟩) hb hγ _).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
      exact ae_of_all _ (backward_bound hu hb hγ ⟨hs.1.le,hs.2⟩ ht.2)
    have he := ((backward_limit hu hb hγ ht v).sub_const
      (softQ b γ (u t) v)).abs.const_mul (linearEnergy v)
    rw [sub_self,abs_zero,mul_zero] at he
    exact he
  rw [integral_zero] at he
  exact he

end Approximation
end Fisher

end FengWangKac.Boltzmann
