import FengWangKac.BoltzmannHSUvTrial

/-! # Time-dependent dual tests saturate the entropy loss on each interval -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P N G Z V σ d₀ p q τ₀ η₀ : ℝ}
variable {t Λ I : ℝ} {X₀ : Spin}
open Viscosity
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
open Fisher Fisher.Temporal
variable {K₀ D₀ : ℝ} {f₀ f₁ g₀ g₁ ψ : Velocity → ℝ} {W : Rate}
variable {z : Event} {H : Event → ℝ} {R₀ : ℕ → Rate}
theorem exactTest_joint (hu : Measurable (Function.uncurry u)) (n : ℕ) :
    Measurable (fun z : ℝ × Event => exactTest (u z.1) n z.2) := by
  have hp (P : Event → Pair) (hP : Measurable P) :
      Measurable (fun z : ℝ × Event => product (u z.1) (u z.1) (P z.2)) :=
    (hu.comp (measurable_fst.prodMk ((hP.comp measurable_snd).fst))).mul
      (hu.comp (measurable_fst.prodMk ((hP.comp measurable_snd).snd)))
  have ha : Measurable after := by
    rw [show after = before ∘ reversal from funext fun x => (before_reverse x).symm]
    exact measurable_fst.comp reversal.measurable
  have hm : Measurable (fun z : ℝ × Event => signedLog (u z.1) z.2) :=
    (hp before measurable_fst).log.sub (hp after ha).log
  exact Measurable.ite (measurableSet_le hm.abs measurable_const) hm measurable_const

theorem trial_joint (b : Angular) (γ : ℝ) (hu : Measurable (Function.uncurry u)) (n : ℕ) :
    Measurable (fun z : ℝ × Pair => trial b γ n (u z.1) z.2) := by
  let W := cutoff b γ (fraction n)
  have ht := exactTest_joint hu n
  have hr : Measurable (fun z : ℝ × Event =>
      W z.2 * reward W.pair (exactTest (u z.1) n) z.2) :=
    (W.measurable.comp measurable_snd).mul
      (ht.sub ((ht.comp (measurable_fst.prodMk (reversal.measurable.comp
        measurable_snd))).exp.sub measurable_const))
  have hp : Measurable (fun z : (ℝ × Pair) × Direction => (z.1.1,z.1.2,z.2)) := by fun_prop
  exact ((hr.comp hp).stronglyMeasurable.integral_prod_right' (ν := surface)).measurable

theorem score_meas (b : Angular) (γ : ℝ) (hu : Measurable (Function.uncurry u)) (n : ℕ) :
    Measurable (fun r => score b γ n (u r)) := by
  have hp : Measurable (fun z : ℝ × Pair => product (u z.1) (u z.1) z.2) :=
    (hu.comp (measurable_fst.prodMk measurable_snd.fst)).mul
      (hu.comp (measurable_fst.prodMk measurable_snd.snd))
  exact measurable_const.mul ((hp.mul (trial_joint b γ hu n)).stronglyMeasurable
    |>.integral_prod_right' (ν := volume) |>.measurable)

theorem integrated_saturation (h : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ t) :
    Tendsto (fun n => ∫ r in Ioc s t, score b γ n (u r)) atTop
      (𝓝 (boltzmannEntropy (u s) - boltzmannEntropy (u t))) := by
  rw [← StrongLimit.entropy_balance_real h hs ht]
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (score_meas b γ h.joint n).aestronglyMeasurable)
    (h.dissipative.production_integrable hs ht) ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hh := score_bounds h (hs.trans hr.1.le) n
    exact (Real.norm_of_nonneg hh.1).trans_le hh.2
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact saturation h (hs.trans hr.1.le)

end FengWangKac.Boltzmann.Continuation.PairLimit
