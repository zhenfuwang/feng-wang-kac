import FengWangKac.BoltzmannWindowJoint
import FengWangKac.BoltzmannPairLimitReverse
import FengWangKac.BoltzmannCompactChaosTransfer

/-! # Uniform entropy and marginal convergence on a positive time interval -/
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

variable {idx : ℕ → ℕ}

namespace Window

structure Chaos (Z : ∀ n, ℝ → State n) (u : ℝ → Velocity → ℝ) (s t : ℝ) : Prop where
  finite : ∀ n, 2 ≤ n → ∀ r ∈ Icc s t, EntropyPair (Z n r) (tensorDensity (u r))
  entropy : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ r ∈ Icc s t, entropyAt Z u n r ≤ ε
  marginals : ∀ j : ℕ, 0 < j → ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ r ∈ Icc s t,
    marginalDistance Z u j n r ≤ ε

theorem Chaos.point (h : Chaos Z u s t) (hr : r ∈ Icc s t) : Point Z u r := by
  refine tendsto_order.mpr ⟨fun y hy => ?_,fun y hy => ?_⟩
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact hy.trans_le (h.finite n hn r hr).entropy_nonneg
  filter_upwards [h.entropy (y/2) (half_pos hy)] with n hn
  exact (hn r hr).trans_lt (half_lt_self hy)

theorem of_ae (hP : P.Limit φ u) (hf : Datum f C a L) (hb : b.Folded)
    (hγ : VerySoft γ) (hs : 0 < s) (ht : s < t)
    (hp : Point (particles hf.slice hb hγ) u s)
    (hd : ∀ᵐ r ∂volume.restrict (Ioo s t), Point (particles hf.slice hb hγ) u r) :
    Chaos (particles hf.slice hb hγ) u s t := by
  let Z := particles hf.slice hb hγ
  have hd' : ∀ᵐ r ∂volume.restrict (Ioo s t), Point Z (version P φ) r := by
    filter_upwards [hd,ae_restrict_mem measurableSet_Ioo] with r h hr
    exact (point_ae hP (hs.le.trans hr.1.le)).mp h
  have he := fun ε => compact hP hf hb hγ hs ht ((point_ae hP hs.le).mp hp) hd' (ε := ε)
  refine ⟨fun n hn _ hr => tensor_pair_congr
    (finite hP hf hb hγ hn (hs.le.trans hr.1)) (version_eq hP (hs.le.trans hr.1)),?_,fun j hj => ?_⟩
  · intro ε hε
    filter_upwards [he ε hε] with n hn r hr
    exact (tensor_entropy_congr (Z n r) (version_eq hP (hs.le.trans hr.1))).symm.trans_le (hn r hr)
  · intro ε hε
    have hp : 0 < 2*(j:ℝ) := by positivity
    filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop j,
      he (ε^2/(2*j)) (by positivity)] with n hn hjn hn' r hr
    have ht := hs.le.trans hr.1
    rw [marginalDistance,dif_pos hjn]
    have h := (law hf.slice hb hγ hn ht).symmetric.sharp_pinsker
      (finite hP hf hb hγ hn ht) (version_density hP ht) hj hjn
    refine le_trans (le_of_eq (integral_congr_ae ?_))
      (h.trans ((sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hn' r hr) hp.le)).trans_eq ?_))
    · filter_upwards [tensor_ae (version_eq hP ht) j] with V hv
      rw [hv]
    rw [mul_div_cancel₀ _ hp.ne',sqrt_sq hε.le]

open PairLimit

theorem iff_pair (hP : P.Limit φ u) (hf : Datum f C a L) (hb : b.Folded)
    (hγ : VerySoft γ) (hs : 0 < s) (ht : s < t)
    (hp : Point (particles hf.slice hb hγ) u s) :
    Chaos (particles hf.slice hb hγ) u s t ↔
      ∀ᵐ r ∂volume.restrict (Ioo s t), PairConvergence (particles hf.slice hb hγ) (version P φ) r := by
  constructor
  · intro h
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have h₀ := hs.le.trans hr.1.le
    exact pair_of_point (version_density hP h₀)
      ((point_ae hP h₀).mp (h.point (Ioo_subset_Icc_self hr)))
      (fun _ hn => (law hf.slice hb hγ hn h₀).symmetric)
      (fun _ hn => finite hP hf hb hγ hn h₀)
  intro h
  apply of_ae hP hf hb hγ hs ht hp
  filter_upwards [h,ae_restrict_mem measurableSet_Ioo] with r he hr
  exact (point_ae hP (hs.le.trans hr.1.le)).mpr
    (at_time_from hP hf hb hγ hs.le hr.1.le ((point_ae hP hs.le).mp hp)
      (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioo_right hr.2) h) he)

end Window
end Continuation.CompactChaos
end FengWangKac.Boltzmann
