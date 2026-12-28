import FengWangKac.KacPairCoefficient
import FengWangKac.KacRowEnergy
import FengWangKac.ItoFourthSlices

/-! # Fourth moment control for each singular ordered-pair coefficient -/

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
variable {h : Sample W hn μ Q X} {g : Sample W' hm μ' P Z}
    {S : Ito.Space (Ω × Ξ) (JointNoise N M)}

def pairIntegrand (X : ℝ → Ω → Configuration N) (r : Component N) (j : Fin N)
    (k : Fin 3) (w : ℝ × Ω) := pairEntry r j k (Ito.state X w)

theorem PairCost.entry_fourth (hc : PairCost W) (hn : 0 < N) (r : Component N)
    (hne : r.1 ≠ j) (k : Fin 3) : Integrable (fun V => ‖pairEntry r j k V‖^4) W.law := by
  refine ((hc hne).const_mul 16).mono'
    ((pairEntry_measurable r j k).norm.pow_const 4).aestronglyMeasurable ?_
  filter_upwards with V
  rw [Real.norm_of_nonneg (show 0 ≤ ‖pairEntry r j k V‖^4 by positivity)]
  exact pairEntry_fourth hn r j k V

theorem Sample.pair_predictable (h : Sample W hn μ Q X) (g : Sample W' hm μ' P Z)
    (r : Component N) (j : Fin N) (k : Fin 3) :
    Measurable[Ito.predictable (Ito.joint h.filtration g.filtration)]
      (pairIntegrand (primaryPath Ξ X) r j k) :=
  (pairEntry_measurable r j k).comp (h.primary_state g)

theorem Sample.pair_fourth [IsFiniteMeasure Q] [IsProbabilityMeasure P]
    (h : Sample W hn μ Q X) (g : Sample W' hm μ' P Z) (hc : PairCost W)
    (r : Component N) (hne : r.1 ≠ j) (k : Fin 3) :
    Ito.FourthEnergy (Q.prod P) (pairIntegrand (primaryPath Ξ X) r j k) := by
  have hi := hc.entry_fourth hn r hne k
  refine Ito.FourthEnergy.of_slices (Ito.measurable_of_predictable
    (h.pair_predictable g r j k)) (B := ∫ V, ‖pairEntry r j k V‖^4 ∂W.law)
    (integral_nonneg fun _ => by positivity) ?_
  intro t ht
  simp only [pairIntegrand,Ito.state,if_pos ht,primaryPath]
  refine ⟨(h.process.comp_int ht.le hi).comp_fst P,?_⟩
  rw [integral_fun_fst (fun x => ‖pairEntry r j k (X t x)‖^4)]
  simpa only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul,Real.norm_eq_abs,
    abs_pow,abs_abs] using h.process.integral_norm_le ht.le hi

end FengWangKac.KacProcess
