import FengWangKac.BoltzmannLargeTimeCriterion
import FengWangKac.BoltzmannCompactChaosTransfer

/-! # Transfer of a joint large-time and large-particle limit from a Maxwellian -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Late
open Continuation Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {m : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
variable {I J B' : ℝ}
variable {ρ : Velocity → ℝ} {q₁ : Velocity → ℝ} {q₂ H : Pair → ℝ}
variable {hf : PositiveDensity f} {hg : PositiveDensity g}
variable {E : Type*} [MeasurableSpace E] {π₀ : Measure E}
variable {D₀ : Jump π₀} {y : E → ℝ} {U : E × Direction → ℝ} {P : Event → ℝ}
open ParticleFI ParticleFI.Marginal
variable {a₀ j₀ k₀ n₀ : ℕ} {i₀ i₁ : Fin m}
variable {e : Fin j₀ ⊕ Fin m ≃ Fin n}
open Viscosity Partial Partial.Smoothing Terminal Appendix
variable {P : Scheme b γ f} {r₀ : ℕ}

theorem TailSmall.compare {H J : ℕ → ℝ → ℝ} {e : ℝ → ℝ}
    (hh : TailSmall H) (he : Tendsto e atTop (𝓝 0)) (hK : 0 ≤ K)
    (hj : ∀ n, 2 ≤ n → ∀ t, 0 ≤ t → J n t ≤ K*H n t + e t) :
    TailSmall J := by
  intro ε hε
  obtain ⟨η,hη,hb⟩ := small_factor (half_pos hε) K
  obtain ⟨T,hT,ht⟩ := hh η hη
  obtain ⟨S,hs⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨max T S,hT.trans (le_max_left _ _),?_⟩
  filter_upwards [ht,eventually_ge_atTop 2] with n hn hn' t h
  obtain ⟨ha,hc⟩ := max_le_iff.mp h
  refine (hj n hn' t (zero_le_one.trans (hT.trans ha))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (hn t ha) hK,hb,hs t hc]

theorem transfer_late (hP : P.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (h : TailSmall (stationaryAt (particles hf.slice hb.folded hγ) (equilibriumDensity f))) :
    TailSmall (entropyAt (particles hf.slice hb.folded hγ) u) := by
  obtain ⟨_,M,a',_,hg⟩ := thermal_stationary P.heat (bulk f)
  have hr := (version_limit hP).relaxes hb
  obtain ⟨c',B,hB⟩ := CompactChaos.uniform_floor P φ hb
  have hv := hr.2.sqrt.const_mul (LongTime.expense M a' c' B)
  rw [sqrt_zero,mul_zero] at hv
  have hD := (hB 0 le_rfl).exponent
  have hK : 0 ≤ 1+1/LongTime.increment a' B :=
    add_nonneg zero_le_one (one_div_nonneg.mpr (increment_pos hg.bounds.decay hD).le)
  refine h.compare hv hK ?_
  intro n hn t ht
  have hc := LongTime.compare (n := n) (by omega) hg.density (version_density hP ht)
    (upper_datum hg.density hg.bounds) (hB t ht) (hg.finite hf.slice hb.folded hγ hn ht)
  exact (tensor_entropy_congr _ (version_eq hP ht)).symm.trans_le hc.2

theorem marginal_late (hP : P.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (h : TailSmall (entropyAt (particles hf.slice hb.folded hγ) u)) (hj : 0 < r₀) :
    TailSmall (marginalDistance (particles hf.slice hb.folded hγ) u r₀) := by
  let Z := particles hf.slice hb.folded hγ
  intro ε hε
  have hp : 0 < 2*(r₀:ℝ) := by positivity
  obtain ⟨T,hT,hu⟩ := h (ε^2/(2*r₀)) (by positivity)
  refine ⟨T,hT,?_⟩
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop r₀,hu] with n hn hjn hn' t ht
  have ht' := zero_le_one.trans (hT.trans ht)
  rw [marginalDistance,dif_pos hjn]
  have he := (LongTime.law hf.slice hb.folded hγ hn ht').symmetric.sharp_pinsker
    (CompactChaos.finite hP hf hb.folded hγ hn ht') (version_density hP ht') hj hjn
  have hf' : normalizedEntropy (Z n t) (tensorDensity (version P φ t)) ≤ ε^2/(2*r₀) :=
    (tensor_entropy_congr _ (version_eq hP ht')).trans_le (hn' t ht)
  refine le_trans (le_of_eq (integral_congr_ae ?_))
    (he.trans ((sqrt_le_sqrt (mul_le_mul_of_nonneg_left hf' hp.le)).trans_eq ?_))
  · filter_upwards [tensor_ae (version_eq hP ht') r₀] with V hv
    rw [hv]
  rw [mul_div_cancel₀ _ hp.ne',sqrt_sq hε.le]

end Late
end FengWangKac.Boltzmann
