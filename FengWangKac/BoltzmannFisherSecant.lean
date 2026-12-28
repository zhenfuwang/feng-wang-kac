import FengWangKac.BoltzmannFisherInequality
import FengWangKac.BoltzmannLongChain

/-! # Backward difference quotients up to the terminal time of a logarithmic solution -/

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

theorem secant (hu : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (hs : s ∈ Ico 0 t) (ht : t ≤ T) (v : Velocity) :
    ∃ y ∈ Ioo s t, (t-s)⁻¹ * (u t v-u s v) = softQ b γ (u y) v := by
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope (fun r => u r v)
    (fun r => softQ b γ (u r) v) hs.2 ((hu.continuous_time v).mono (Icc_subset_Icc hs.1 ht))
    (fun r hr => LongTime.slice_derivative hu hb hγ v
      ⟨hs.1.trans_lt hr.1,hr.2.trans_le ht⟩)
  exact ⟨y,hy,(inv_mul_eq_div _ _).trans he.symm⟩

theorem backward_limit (hu : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (ht : t ∈ Ioc 0 T) (v : Velocity) :
    Tendsto (fun s => (t-s)⁻¹ * (u t v-u s v)) (𝓝[<] t) (𝓝 (softQ b γ (u t) v)) := by
  have hc := Spread.collision_continuous hu hb hγ v t (Ioc_subset_Icc_self ht)
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  obtain ⟨δ,hδ,h⟩ := Metric.continuousWithinAt_iff.mp hc ε hε
  filter_upwards [Ioo_mem_nhdsLT ht.1,Ioo_mem_nhdsLT (sub_lt_self t hδ)] with s hs hs'
  obtain ⟨y,hy,he⟩ := secant hu hb hγ ⟨hs.1.le,hs.2⟩ ht.2 v
  rw [he]
  refine h ⟨hs.1.le.trans hy.1.le,hy.2.le.trans ht.2⟩ ?_
  rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hy.2)]
  linarith only [hs'.1,hy.1]

theorem backward_bound (hu : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (hs : s ∈ Ico 0 t) (ht : t ≤ T) (v : Velocity) :
    ‖linearEnergy v * |error b γ (u t) (u s) (t-s)⁻¹ v|‖ ≤
      2 * (linearEnergy v * bell (fluxConstant L C a b) (a/2/2) v) := by
  obtain ⟨y,hy,he⟩ := secant hu hb hγ hs ht v
  have hm (r) (hr : r ∈ Icc 0 T) := soft_majorant (hu.slice r hr) hb hγ v
  rw [norm_mul,Real.norm_of_nonneg (linearEnergy_pos v).le,Real.norm_eq_abs,abs_abs,
    error,he,← Real.norm_eq_abs,mul_left_comm,two_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
    (hm y ⟨hs.1.trans hy.1.le,hy.2.le.trans ht⟩) (hm t ⟨hs.1.trans hs.2.le,ht⟩)))
      (linearEnergy_pos v).le

end Approximation
end Fisher

end FengWangKac.Boltzmann
