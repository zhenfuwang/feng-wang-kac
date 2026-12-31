import FengWangKac.BoltzmannPairLimitStatistic

/-! # Dominated limits of bounded particle observables along a time interval -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Terminal Appendix
variable {W' : Rate} {z : Event} {H H' : Event → ℝ} {J J' : Pair → ℝ}

theorem intervals {Y : ℕ → ℝ → ℝ} {X : ℝ → ℝ}
    (ht : s ≤ t) (hi : ∀ᶠ m in atTop, IntervalIntegrable (Y m) volume s t)
    (hb : ∀ᶠ m in atTop, ∀ r ∈ Ioc s t, ‖Y m r‖ ≤ B)
    (hl : ∀ᵐ r ∂volume.restrict (Ioc s t), Tendsto (fun m => Y m r) atTop (𝓝 (X r))) :
    IntervalIntegrable X volume s t ∧
      Tendsto (fun m => ∫ r in s..t, Y m r) atTop (𝓝 (∫ r in s..t, X r)) := by
  simp only [intervalIntegrable_iff_integrableOn_Ioc_of_le ht,intervalIntegral.integral_of_le ht]
    at hi ⊢
  let μ := volume.restrict (Ioc s t)
  have hB : Integrable (fun _ => B) μ := integrableOn_const (by simp [Real.volume_Ioc])
  have hm : ∀ᶠ m in atTop, AEStronglyMeasurable (Y m) μ := hi.mono fun _ h => h.1
  have hd : ∀ᶠ m in atTop, ∀ᵐ r ∂μ, ‖Y m r‖ ≤ B :=
    hb.mono fun _ h => (ae_restrict_mem measurableSet_Ioc).mono h
  obtain ⟨k,hk⟩ := eventually_atTop.mp hm
  have hs : AEStronglyMeasurable X μ :=
    aestronglyMeasurable_of_tendsto_ae (f := fun m => Y (m+k)) atTop
      (fun m => hk _ (Nat.le_add_left k m)) (hl.mono fun _ h => h.comp (tendsto_add_atTop_nat k))
  refine ⟨hB.mono' hs ?_,tendsto_integral_filter_of_dominated_convergence _ hm hd hB hl⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc,hl] with r hr he
  exact le_of_tendsto he.norm (hb.mono fun _ h => h r hr)

theorem mean_le (hJ : Test J M) (hn : 2 ≤ n) (hi : Integrable F)
    (hp : ∀ᵐ V ∂volume, 0 ≤ F V) (hm : ∫ V, F V ≤ 1) :
    ‖mean F J‖ ≤ M/2 := by
  have ht := hJ.statistic hn
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae (ht.int hi).norm (hi.mul_const (M/2)) ?_).trans ?_)
  · filter_upwards [hp] with V hv
    rw [norm_mul,Real.norm_of_nonneg hv]
    exact mul_le_mul_of_nonneg_left (ht.bound _) hv
  rw [integral_mul_const]
  exact mul_le_of_le_one_left ht.nonneg hm

theorem mean_limit (hJ : Test J M) (hn : 2 ≤ n) (hi : Integrable x) :
    Tendsto (fun m : ℕ => mean (restrictEnergy m x) J) atTop (𝓝 (mean x J)) := by
  refine (retained_limit hn ((hJ.statistic hn).int hi)).congr fun m => integral_congr_ae ?_
  filter_upwards [restrictEnergy_ae m x] with V hv
  by_cases hm : V ∈ lowEnergy m n <;> simp [hv,hm]

theorem mean_restricted (hJ : Test J M) (hn : 2 ≤ n) (hx : ParticleLaw f C a x) (R : ℝ) :
    ‖mean (restrictEnergy R x) J‖ ≤ M/2 := by
  have hi := hx.integrable.indicator (lowEnergy_sector R n).measurable
  have he := restrictEnergy_ae R x
  have hp := hx.bounds.mono fun _ hv => hv.1
  refine mean_le hJ hn (hi.congr he.symm) ?_ ?_
  · filter_upwards [he,hp] with V hv hv'
    by_cases h : V ∈ lowEnergy R n <;> simp [hv,h,hv']
  rw [integral_congr_ae he]
  refine (integral_mono_ae hi hx.integrable ?_).trans_eq hx.mass
  filter_upwards [hp] with V hv
  by_cases h : V ∈ lowEnergy R n <;> simp [h,hv]

end Continuation.PairLimit
end FengWangKac.Boltzmann
