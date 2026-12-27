import FengWangKac.BoltzmannDynamicMaximum

/-! # Isolating an integrable part of the entropy rate on the low-energy sector -/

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

def scaleAlong (X : ℝ → State n) (u : ℝ → Velocity → ℝ) (t : ℝ) :=
  entropyScale (X t) (u t)

def termAlong (W : Rate) (X : ℝ → State n) (u : ℝ → Velocity → ℝ)
    (k : Fin n) (t : ℝ) := production W (X t) (u t) k

theorem balance_of_rate (hc : ContinuousOn H (Icc 0 T)) (hn : ∀ t ∈ Icc (0:ℝ) T, 0 ≤ H t)
    (h₀ : H 0 ≤ 3/(n:ℝ)) (hi : ∀ t ∈ Icc (0:ℝ) T, IntervalIntegrable J volume 0 t)
    (he : ∀ t ∈ Icc (0:ℝ) T,
      IntervalIntegrable J' volume 0 t ∧ (∫ r in (0:ℝ)..t, J' r) = H t - H 0)
    (hh : ∀ t ∈ Icc (0:ℝ) T, J' t ≤ B*H t + J t) : Balance n T B H J := by
  refine ⟨hc,hn,h₀,hi,?_⟩
  intro t ht
  have hx : IntervalIntegrable H volume 0 t :=
    (hc.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  have hu := intervalIntegral.integral_mono_on ht.1 (he t ht).1
    ((hx.const_mul B).add (hi t ht)) (fun r hr => hh r (Icc_subset_Icc le_rfl ht.2 hr))
  rw [(he t ht).2,intervalIntegral.integral_add (hx.const_mul B) (hi t ht),
    intervalIntegral.integral_const_mul] at hu
  linarith only [hu]

theorem flow_continuous (hs : Sector S R) (hn : 2 ≤ n) (hw : W.pair.Bounded K)
    (hr : TimeReference u q 0 T R c m) (hx : Band volume S d M x) :
    ContinuousOn (scaleAlong (fun t => (particleForm hn hw).flow t x) u) (Icc 0 T) := by
  obtain ⟨_,hc⟩ := hs.entropy_lipschitz hn hw hr hx le_rfl
  exact hc.continuousOn.add continuousOn_const

theorem flow_identity (hs : Sector S R) (hn : 2 ≤ n) (hw : W.pair.Bounded K)
    (hr : TimeReference u q 0 T R c m) (hx : Band volume S d M x) (he : ExchangeableDensity x)
    (k : Fin n) (ht : t ∈ Icc 0 T) :
    let X := fun t => (particleForm hn hw).flow t x
    let G := fun r => entropyRate W (X r) (u r) (fun v => q r v / u r v) k
    IntervalIntegrable G volume 0 t ∧
      (∫ r in (0:ℝ)..t, G r) = scaleAlong X u t - scaleAlong X u 0 := by
  simpa only [scaleAlong,entropyScale,add_sub_add_right_eq_sub] using
    hs.entropy_balance hn hw hr hx he le_rfl k le_rfl ht.1 ht.2

theorem initial_scale (hg : GaussianDatum f C a) (hf : PositiveDensity f) (hn : 2 ≤ n) :
    entropyScale (hg.low n) f ≤ 3/(n:ℝ) := by
  rw [entropyScale,div_eq_mul_inv]
  linarith only [hg.low_initial hf hn,tail_exp_inv (show 0 < n by omega)]

end Packets.Dynamic

end FengWangKac.Boltzmann
