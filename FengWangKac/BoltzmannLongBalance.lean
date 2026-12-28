import FengWangKac.BoltzmannLongChain

/-! # The full entropy balance on every compact time interval -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}

theorem entropy_balance (hu : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (ht : t ∈ Icc (0:ℝ) T) :
    IntervalIntegrable (fun r => dissipationRate b γ (u r)) volume 0 t ∧
    boltzmannEntropy (u t) + (∫ r in (0:ℝ)..t, dissipationRate b γ (u r)) =
      boltzmannEntropy (u 0) := by
  let q := fun r => entropySlope (freeze u T r)
  let F := fun r v => q r v * softQ b γ (freeze u T r) v
  have hq : Measurable (Function.uncurry q) :=
    hu.curve.measurable.log.add measurable_const
  have hk (r) (hr : r ∈ Icc 0 T) : QuadraticTest (q r) (slopeBound c C A) := by
    unfold q
    rw [freeze_eq u hr]
    exact slope_test (hu.slice r hr)
  have hi : Integrable (Function.uncurry F) ((volume.restrict (Ioc 0 t)).prod volume) :=
    tested_flux hu hb hγ ht hq hk
  have he : (fun r => ∫ v, F r v) =ᵐ[volume.restrict (Ioc 0 t)]
      (fun r => -dissipationRate b γ (u r)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hs : r ∈ Icc (0:ℝ) T := ⟨hr.1.le,hr.2.trans ht.2⟩
    unfold F q
    rw [freeze_eq u hs]
    exact (full_dissipation (hu.slice r hs) hb hγ).2
  have hd : Integrable (fun r => dissipationRate b γ (u r)) (volume.restrict (Ioc 0 t)) := by
    exact (hi.integral_prod_left.congr he).neg.congr (ae_of_all _ fun r => neg_neg _)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr hd,?_⟩
  have hh : boltzmannEntropy (u t) - boltzmannEntropy (u 0) =
      -(∫ r in (0:ℝ)..t, dissipationRate b γ (u r)) := by
    rw [boltzmannEntropy,boltzmannEntropy,← integral_sub
      (entropy_integrable (hu.slice t ht)) (entropy_integrable hu.initial),
      intervalIntegral.integral_of_le ht.1,← integral_neg,← integral_congr_ae he,
      integral_integral_swap (f := F) hi]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    dsimp only
    rw [← entropy_chain hu hb hγ v ht,intervalIntegral.integral_of_le ht.1]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    unfold F q
    rw [freeze_eq u (show r ∈ Icc (0:ℝ) T from ⟨hr.1.le,hr.2.trans ht.2⟩)]
  linarith only [hh]

end LongTime

end FengWangKac.Boltzmann
