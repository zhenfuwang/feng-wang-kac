import FengWangKac.BoltzmannDynamicBalance
import FengWangKac.BoltzmannTiltSmallFlux

/-! # Charging all but the large-change production to the entropy scale -/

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

open Matching.Tilt

def cutPath (hg : GaussianDatum f C a) (hn : 2 ≤ n) (hb : b.Folded)
    (hγ : VerySoft γ) (ε t : ℝ) : State n :=
  (regularized hn hb hγ.nonpos ε).flow t (hg.low n)

def Accurate (b : Angular) (γ L c C a A ε : ℝ) (n : ℕ) :=
  densityCutError L C a γ b ε ≤
    (n:ℝ)⁻¹ * gaussianFloor c A (√(tailLevel C a*n))

theorem accurate_cuts (hf : LogSlice f c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (hn : 2 ≤ n) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), GoodCut b ε ∧ Accurate b γ L c C a A ε n := by
  have hp := hf.bounds.floor_pos (√(tailLevel C a*n))
  have hn' : 0 < n := by omega
  exact (eventually_good_cut hb).and ((densityCutError_limit hb hγ L C a).eventually
    (Iic_mem_nhds (mul_pos (by positivity : 0 < (n:ℝ)⁻¹) hp)))

theorem cut_rate (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hp : CenteredPrice b γ c C a L (tailLevel C a) B) (hn : 2 ≤ n)
    (he : GoodCut b ε) (hd : Accurate b γ L c C a A ε n)
    (hx : SectorLaw (lowEnergy (tailLevel C a) n) x) (k : Fin n) :
    entropyRate (cutoff b γ ε) x f (fun v => softQ b γ f v / f v) k ≤
      (B+1)*entropyScale x f + production (largeCut b γ ε) x f k := by
  have hs := lowEnergy_sector (tailLevel C a) n
  let U := smallDeflection 1
  let W := cutoff b γ ε
  have h := he.part hγ
  have h₁ := U.part h
  have h₂ := U.compl.part h
  apply hf.rate_le hγ he hs hx hd
  rw [production_split (U.partition W) h₁ h₂ hf.density hf.bounds hs hx k,add_sub_cancel_right]
  exact add_le_add (hp hf h₁ (smallDeflection_support W) hn hx k) le_rfl

end Packets.Dynamic

end FengWangKac.Boltzmann
