import FengWangKac.BoltzmannDynamicCutViolation
import FengWangKac.BoltzmannLocalWildSolution

/-! # Exact production on the conditioned branch for a matched bounded collision rate -/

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

def branch (h : GaussianCurve u T c C a A) (hn : 2 ≤ n) (hw : W.pair.Bounded K)
    (t : ℝ) : State n :=
  (particleForm hn hw).flow t ((h.datum (left_mem_Icc.mpr h.time)).low n)

def Exact (n : ℕ) (T : ℝ) (H J : ℝ → ℝ) : Prop :=
  Balance n T 0 H J ∧ ∀ t ∈ Icc 0 T, (∫ r in (0:ℝ)..t, J r) = H t - H 0

theorem exact_branch (h : GaussianCurve u T c C a A) (hs : SolvesCutoff W u T)
    (hn : 2 ≤ n) (hw : W.pair.Bounded K) (k : Fin n) :
    let X := branch h hn hw
    Exact n T (scaleAlong X u) (termAlong W X u k) := by
  let X := branch h hn hw
  let J := termAlong W X u k
  have hz := left_mem_Icc.mpr h.time
  have hf := h.datum hz
  have hx := hf.low_law (h.density 0 hz) (h.bounds 0 hz) hn
  have he := lowEnergy_sector (tailLevel C a) n
  obtain ⟨_,_,hband⟩ := hx.band
  have hr := h.reference hw hs (√(tailLevel C a*n))
  have hi (t) (ht : t ∈ Icc 0 T) : IntervalIntegrable J volume 0 t ∧
      (∫ r in (0:ℝ)..t, J r) = scaleAlong X u t - scaleAlong X u 0 := by
    simpa only [scaleAlong,entropyScale,add_sub_add_right_eq_sub] using
      he.matched_balance hn hw hr hband hx.symmetric le_rfl k le_rfl ht.1 ht.2
  refine ⟨balance_of_rate (J' := J) (flow_continuous he hn hw hr hband) ?_ ?_
    (fun t ht => (hi t ht).1) hi (fun t _ => by simp [J,X]),fun t ht => (hi t ht).2⟩
  · intro t ht
    exact add_nonneg ((hx.flow he hn hw ht.1).entropy he
      (h.density t ht) (h.bounds t ht)).entropy_nonneg (by positivity)
  · simp only [scaleAlong,branch,Form.flow_zero]
    exact initial_scale hf (h.density 0 hz) hn

end Packets.Dynamic

end FengWangKac.Boltzmann
