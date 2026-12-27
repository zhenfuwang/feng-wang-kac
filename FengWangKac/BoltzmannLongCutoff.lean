import FengWangKac.BoltzmannContraction
import FengWangKac.BoltzmannThermalLimit
import FengWangKac.BoltzmannParticleLimit

/-! # Maxwellian entropy contraction for all bounded-frequency approximations -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}

structure Stationary (g : Velocity → ℝ) (d M l D : ℝ) : Prop where
  density : PositiveDensity g
  measurable : Measurable g
  bounds : TwoGaussians g d M l D
  equilibrium : Equilibrium g

theorem local_of_cutoff (hx : CutoffSolution W f C a (fun t => X t)) :
    LocalSolution W f C a X := by
  refine ⟨hx.initial,hx.law,?_⟩
  intro K G hg t ht
  exact (hx.derivative _ (hg.indicator (lowEnergy_sector K n).measurable) t ht).hasDerivWithinAt

theorem bounded_local (hw : W.pair.Bounded K) : LocalFrequency W (fun _ => K) :=
  fun _ => Rate.bounded_of_le hw (W.slice_le measurableSet_Iic)

theorem cut_contraction (hf : LogSlice f c C a A L) (hn : 2 ≤ n) (hb : b.Folded)
    (hγ : γ ≤ 0) (hε : ε ∈ Ioc (0:ℝ) (π/2)) (hg : Stationary g d M l D)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    normalizedEntropy (hf.datum.truncated hn hb hγ ε t) (tensorDensity g) ≤
      normalizedEntropy (hf.datum.truncated hn hb hγ ε s) (tensorDensity g) := by
  have hx := local_of_cutoff (X := hf.datum.truncated hn hb hγ ε)
    (hf.datum.cutoff_solution hn hb hγ hε)
  have hi (r) (hr : 0 ≤ r) := (hx.law r hr).entropy_reference
    hf.bounds.upper_pos hf.bounds.decay hg.density hg.bounds
  exact hx.contraction hf.bounds.decay (bounded_local (cutoff_frequency hb hγ hε.1 hε.2))
    hn hf.density hf.bounds hg.equilibrium hg.density hg.measurable hg.bounds hs hst
    (hi s hs).integrable (hi t (hs.trans hst)).integrable

end LongTime

end FengWangKac.Boltzmann
