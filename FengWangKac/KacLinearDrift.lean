import FengWangKac.KacCostSample

/-! # Drift integrability for unbounded linear observables -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff Topology ENNReal

namespace FengWangKac.KacProcess
open ParticleFisher

variable {N : ℕ} {a : InitialBounds} {W R : RadialWeight N}
variable {f g φ : Configuration N → ℝ} {F G : ℝ → Configuration N → ℝ}
variable {μ ν : Measure (Configuration N)} {t s r c B : ℝ} {A D : Set (Configuration N)}
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {X Y : ℝ → Ω → Configuration N}
variable {hn : 0 < N} {H : Ω → ℝ} {U : Set Ω}
open KacDiffusion Finset Metric Sharp.Difference
variable {z : Velocity} {V : Configuration N} {δ C K D : ℝ}
  {i j : Fin N} {k : Fin 3} {S : Set (Configuration N)}

variable (L : Configuration N →L[ℝ] ℝ)

theorem generator_functional (V : Configuration N) :
    generator L V = L (systemDrift V) := by
  have he : fderiv ℝ (⇑L) = fun _ => L := funext fun _ => L.fderiv
  simp [generator,second,he]

theorem PairCost.drift (hc : PairCost W) (hn : 0 < N) : Integrable systemDrift W.law := by
  have hi (i j : Fin N) (hne : i ≠ j) :
      Integrable (fun V : Configuration N => increment i j (pairDrift N (V i - V j))) W.law := by
    have hm : Measurable (fun V : Configuration N => pairDrift N (V i - V j)) :=
      measurable_const.smul (drift_measurable.comp ((measurable_pi_apply i).sub
        (measurable_pi_apply j)))
    exact ((hc hne).const_mul 8).mono'
      ((increment i j).continuous.measurable.comp hm).aestronglyMeasurable
      (ae_of_all _ fun V => pair_drift hn i j (V i - V j))
  have he : (systemDrift (N := N)) = fun V => ∑ i, ∑ j ∈ Finset.Ioi i,
      increment i j (pairDrift N (V i - V j)) := funext systemDrift_eq
  rw [he]
  exact integrable_finset_sum _ fun i _ =>
    integrable_finset_sum _ fun j hj => hi i j (Finset.mem_Ioi.mp hj).ne

theorem PairCost.generator (hc : PairCost W) (hn : 0 < N) :
    Integrable (KacDiffusion.generator L) W.law := by
  rw [show KacDiffusion.generator L = ⇑L ∘ systemDrift from funext (generator_functional L)]
  exact L.integrable_comp (hc.drift hn)

end FengWangKac.KacProcess
