import FengWangKac.KacLiftedState
import FengWangKac.KacProcessProductLaw

/-! # Preservation of Markov laws on the space carrying the Brownian motions -/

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
variable {M : ℕ} {hm : 0 < M} {W' : RadialWeight M} {μ' : Measure (Configuration M)}
  {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ} {Z : ℝ → Ξ → Configuration M}

theorem Sample.primary (h : Sample W hn μ Q X) (P : Measure Ξ) [IsProbabilityMeasure P] :
    Sample W hn μ (Q.prod P) (primaryPath Ξ X) := by
  refine ⟨⟨h.process.initial,fun t _ => (h.measurable t).comp measurable_fst,?_⟩,
    fun x => h.continuous x.1,fun t ht => ?_,fun x => h.invariant x.1⟩
  · intro I t ν hν
    have hm : MeasurePreserving Prod.fst (Q.prod P) Q := measurePreserving_fst
    have he := Measure.restrict_map (μ := Q.prod P) hm.measurable
      (history_measurable h.process.measurable I)
    rw [hm.map_eq] at he
    change ((Q.prod P).restrict (Prod.fst ⁻¹' history X I)).map (X t ∘ Prod.fst) = ν
    rw [← Measure.map_map (h.measurable _) measurable_fst,← he,h.process.residual hν]
  funext x
  exact congrFun (h.before t ht) x.1

theorem Sample.dynamics [IsProbabilityMeasure Q] {p : Velocity → ℝ} (hp : InitialDensity a p)
    (hw : Packet W (tensorDensity p)) (h : Sample W hn (law (tensorDensity p)) Q X)
    (hF : IsWeakKacSolution F) (hi : F 0 =ᵐ[volume] tensorDensity p) :
    Dynamics (show PositiveDensity p from ⟨hp.pos,hp.mass⟩) F Q X := by
  have hd : PositiveDensity p := ⟨hp.pos,hp.mass⟩
  exact ⟨inferInstance,h.process.start.trans (hd.tensor_law N),fun _ ht =>
    (h.process.marginal ht).trans (product_marginal hn hp hw hF hi ht),
    h.conservative,W,hn,h.process⟩

end FengWangKac.KacProcess
