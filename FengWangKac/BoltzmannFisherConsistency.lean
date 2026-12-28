import FengWangKac.BoltzmannFisherSourceLimit

/-! # Weighted convergence of the residual for two approximated slices -/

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

theorem error_bound (hf : LogSlice f c C a A L) (hg : LogSlice g c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) (r : ℝ) (v : Velocity) :
    ‖linearEnergy v * |error b γ f g r v|‖ ≤
      2*|r| * (linearEnergy v * bell C a v) +
        linearEnergy v * bell (fluxConstant L C a b) (a/2/2) v := by
  have hf' := (abs_of_pos (hf.density.pos v)).trans_le (hf.bounds.upper v)
  have hg' := (abs_of_pos (hg.density.pos v)).trans_le (hg.bounds.upper v)
  have he : |f v-g v| ≤ 2 * bell C a v := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add hf' hg')
  have hs := soft_majorant hf hb hγ v
  rw [Real.norm_eq_abs] at hs
  rw [norm_mul,Real.norm_of_nonneg (linearEnergy_pos v).le,Real.norm_eq_abs,abs_abs,error]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sub _ _) (linearEnergy_pos v).le)
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left he (abs_nonneg r)) hs) (linearEnergy_pos v).le).trans_eq
      (by ring)

theorem defect_limit (hs : ∀ n, LogSlice (seq n) c C a A L)
    (hs' : ∀ n, LogSlice (seq' n) c C a A L)
    (ht : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v)))
    (ht' : ∀ v, Tendsto (fun n => seq' n v) atTop (𝓝 (g v)))
    (hb : b.Folded) (hγ : VerySoft γ) (r : ℝ) :
    Tendsto (fun n => defect b γ (seq n) (seq' n) r) atTop (𝓝 (defect b γ f g r)) := by
  have ha := (hs 0).bounds.decay
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (error_int (hs n) (hs' n) hb hγ r).aestronglyMeasurable)
    (((energy_bell ha C).const_mul (2*|r|)).add''
      (energy_bell (half_pos (half_pos ha)) (fluxConstant L C a b)))
    (fun n => ae_of_all _ (error_bound (hs n) (hs' n) hb hγ r))
    (ae_of_all _ fun v => ?_)
  exact ((((ht v).sub (ht' v)).const_mul r).sub (source_limit hs ht hb hγ v)).abs.const_mul _

end Approximation
end Fisher

end FengWangKac.Boltzmann
