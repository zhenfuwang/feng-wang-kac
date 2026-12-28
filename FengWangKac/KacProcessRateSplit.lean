import FengWangKac.KacProcessRateBound

/-! # Splitting the common moment envelope at an arbitrary scale -/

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

theorem Split.combine (hf : Split W f) (hg : Split W g) (hK : 0 ≤ K) :
    Split W (fun V => K * (|f V| + |g V|)) := by
  obtain ⟨A,hA,a,ha,pa,ba⟩ := hf
  obtain ⟨B,hB,b,hb,pb,bb⟩ := hg
  refine ⟨K * (A+B),by positivity,fun V => K * (a V + b V),(ha.add hb).const_mul K,
    fun V => mul_nonneg hK (add_nonneg (pa V) (pb V)),?_⟩
  intro δ hd he V
  rw [abs_of_nonneg (by positivity : 0 ≤ K * (|f V| + |g V|))]
  refine (mul_le_mul_of_nonneg_left (add_le_add (ba δ hd he V) (bb δ hd he V)) hK).trans_eq ?_
  ring

theorem split_envelope (W : RadialWeight N) (hn : 0 < N)
    (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (hK : 0 ≤ K) :
    Split W (rateEnvelope φ K) :=
  (generator_split W hn (hc.pow 2) (compact_power hk (by decide : 0 < 2))).combine
    (generator_split W hn hc hk) (by positivity : 0 ≤ 6 + 12 * K)

end FengWangKac.KacProcess
