import FengWangKac.BoltzmannCompactChaosUniform

/-! # Equivalence of almost-everywhere entropic convergence and uniform chaos -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.CompactChaos
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Terminal Appendix

theorem transfer (hP : P.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hd : DenseTimes (particles hf.slice hb.folded hγ) u) : UniformChaos (particles hf.slice hb.folded hγ) u := by
  let Z := particles hf.slice hb.folded hγ
  have hd' : DenseTimes Z (version P φ) := by
    intro r T hr hT
    obtain ⟨s,hs,h⟩ := hd r T hr hT
    exact ⟨s,hs,(point_ae hP (hr.trans hs.1.le)).mp h⟩
  have he := uniform hP hf hb hγ hd'
  have hu : UniformlySmall (entropyAt Z u) := by
    intro ε hε
    filter_upwards [he ε hε] with n hn t ht
    exact (tensor_entropy_congr (Z n t) (version_eq hP ht)).symm.trans_le (hn t ht)
  have hF (n) (hn : 2 ≤ n) (t) (ht : 0 ≤ t) : EntropyPair (Z n t) (tensorDensity (u t)) :=
    tensor_pair_congr (finite hP hf hb.folded hγ hn ht) (version_eq hP ht)
  refine ⟨hF,hu,hu.limit ?_,fun j hj => UniformlySmall.limit ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact (hF n hn 0 le_rfl).entropy_nonneg
  · intro ε hε
    have hp : 0 < 2*(j:ℝ) := by positivity
    filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop j,
      he (ε^2/(2*j)) (by positivity)] with n hn hjn hn' t ht
    rw [marginalDistance,dif_pos hjn]
    have h := (law hf.slice hb.folded hγ hn ht).symmetric.sharp_pinsker
      (finite hP hf hb.folded hγ hn ht) (version_density hP ht) hj hjn
    refine le_trans (le_of_eq (integral_congr_ae ?_))
      (h.trans ((sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hn' t ht) hp.le)).trans_eq ?_))
    · filter_upwards [tensor_ae (version_eq hP ht) j] with V hv
      rw [hv]
    rw [mul_div_cancel₀ _ hp.ne',sqrt_sq hε.le]
  filter_upwards [eventually_ge_atTop j] with n hn
  rw [marginalDistance,dif_pos hn]
  exact integral_nonneg fun _ => abs_nonneg _

theorem point (h : UniformChaos Z u) (ht : 0 ≤ t) : Point Z u t := by
  refine tendsto_order.mpr ⟨fun y hy => ?_,fun y hy => ?_⟩
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact hy.trans_le (h.finite n hn t ht).entropy_nonneg
  filter_upwards [h.uniform (y/2) (half_pos hy)] with n hn
  exact (hn t ht).trans_lt (half_lt_self hy)

theorem iff_ae (hP : P.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) :
    UniformChaos (particles hf.slice hb.folded hγ) u ↔
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), Point (particles hf.slice hb.folded hγ) u t := by
  refine ⟨fun h => ?_,fun he => transfer hP hf hb hγ (dense_of_ae he)⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact point h (le_of_lt ht)

end Continuation.CompactChaos
end FengWangKac.Boltzmann
