import FengWangKac.BoltzmannRestrictedProduct
import FengWangKac.BoltzmannSectorContraction
import FengWangKac.BoltzmannLocalUnique

/-! # Entropy contraction for locally bounded collision frequencies -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {X Y : ℝ → State n} {C' a' : ℝ}
variable {g : Velocity → ℝ} {d m l r δ q : ℝ}

namespace LocalSolution

theorem restrict_contraction (hX : LocalSolution W f C' a' X) (ha : 0 < a')
    (hw : LocalFrequency W B) (hn : 2 ≤ n) (hf : PositiveDensity f)
    (h : TwoGaussians f c C a A) (he : Equilibrium g) (hg : PositiveDensity g)
    (hm : Measurable g) (h' : TwoGaussians g d M l L)
    (hs : 0 ≤ s) (hst : s ≤ t) (K : ℝ) :
    normalizedEntropy (restrictEnergy K (X t)) (tensorDensity g) ≤
      normalizedEntropy (restrictEnergy K (X s)) (tensorDensity g) := by
  obtain ⟨_,_,hx⟩ := restrict_band hX.initial hf h K
  obtain ⟨_,hi,hh⟩ := (lowEnergy_sector K n).equilibrium_balance hx
    (restrict_exchangeable hX.initial K) he hg hm h' hn (hw (pairCap K n)) hs hst
  rw [hX.restrict_eq ha hw hn (hs.trans hst),hX.restrict_eq ha hw hn hs]
  exact sub_nonneg.mp (hh.trans_eq hi.symm)

/-- For an equilibrium reference the full particle entropy decreases.
The two endpoint integrability hypotheses suffice for the exhaustion step. -/
theorem contraction (hX : LocalSolution W f C' a' X) (ha : 0 < a')
    (hw : LocalFrequency W B) (hn : 2 ≤ n) (hf : PositiveDensity f)
    (h : TwoGaussians f c C a A) (he : Equilibrium g) (hg : PositiveDensity g)
    (hm : Measurable g) (h' : TwoGaussians g d M l L)
    (hs : 0 ≤ s) (hst : s ≤ t)
    (hi : Integrable (entropyDensity (X s) (tensorDensity g)))
    (hj : Integrable (entropyDensity (X t) (tensorDensity g))) :
    normalizedEntropy (X t) (tensorDensity g) ≤ normalizedEntropy (X s) (tensorDensity g) :=
  le_of_tendsto_of_tendsto (restrict_entropy_limit hn hj) (restrict_entropy_limit hn hi)
    (Eventually.of_forall fun K => hX.restrict_contraction ha hw hn hf h he hg hm h' hs hst K)

end LocalSolution
end FengWangKac.Boltzmann
