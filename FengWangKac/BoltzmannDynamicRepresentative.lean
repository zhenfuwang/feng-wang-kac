import FengWangKac.BoltzmannDynamicMatched
import FengWangKac.BoltzmannCollisionCongr
import FengWangKac.BoltzmannRepresentative

/-! # Invariance of the production functional under changes of density representative -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Packets.Dynamic
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J J' : ℝ → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}

theorem density_ae (hf : PositiveDensity f) (hg : PositiveDensity g)
    (he : velocityLaw f = velocityLaw g) : f =ᵐ[volume] g := by
  have hh := (withDensity_eq_iff_of_sigmaFinite
    hf.integrable.aemeasurable.ennreal_ofReal hg.integrable.aemeasurable.ennreal_ofReal).mp he
  filter_upwards [hh] with v hv
  exact (ENNReal.ofReal_eq_ofReal_iff (hf.pos v).le (hg.pos v).le).mp hv

theorem production_congr (hf : PositiveDensity f) (hg : PositiveDensity g)
    (he : f =ᵐ[volume] g) (W : Rate) (F : Configuration n → ℝ) (k : Fin n) :
    production W F f k = production W F g k := by
  have hp : projection W f =ᵐ[volume] projection W g := by
    filter_upwards [Q_congr W he,he] with v hv hv'
    rw [projection_eq hf,projection_eq hg,hv,hv']
  have hm : marginalMean F k (projection W f) = marginalMean F k (projection W g) := by
    apply integral_congr_ae
    filter_upwards [ae_all_labels (n := n) hp] with V hv
    rw [hv k]
  have hl (i j : Fin n) (hij : i ≠ j) :
      logPair W F (tensorDensity f) i j = logPair W F (tensorDensity g) i j := by
    rw [logPair_eq W _ _ hij,logPair_eq W _ _ hij]
    apply integral_congr_ae
    filter_upwards [(W.particle hij).ae_first (tensor_ae he n),
      (W.particle hij).ae_target (tensor_ae he n)] with z hz hz'
    simp only [Jump.logFlux,likelihood,hz,hz']
  rw [production,production,hm]
  congr 2
  unfold pairs
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with h
  · exact hl i j h.ne
  exact rfl

theorem along_congr (hu : ∀ t ∈ Icc 0 T, PositiveDensity (u t))
    (hq : ∀ t ∈ Icc 0 T, PositiveDensity (q t))
    (he : ∀ t ∈ Icc 0 T, velocityLaw (u t) = velocityLaw (q t))
    (W : Rate) (X : ℝ → State n) (k : Fin n) :
    EqOn (scaleAlong X u) (scaleAlong X q) (Icc 0 T) ∧
    EqOn (termAlong W X u k) (termAlong W X q k) (Icc 0 T) := by
  have hh (t) (ht : t ∈ Icc 0 T) := density_ae (hu t ht) (hq t ht) (he t ht)
  refine ⟨fun t ht => ?_,fun t ht => production_congr (hu t ht) (hq t ht) (hh t ht) W _ k⟩
  rw [scaleAlong,scaleAlong,entropyScale,entropyScale,tensor_entropy_congr _ (hh t ht)]

end Packets.Dynamic

end FengWangKac.Boltzmann
