import FengWangKac.BoltzmannLocalUpdate

/-! # Density representatives for positive mixtures of laws -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Uniformization.Local
open JointEntropyPair Sharp Sharp.Rosenthal Sums

variable {n j : ℕ} {W : Rate} {a A c C B D d K L M R T r s t : ℝ}
variable {u : ℝ → Velocity → ℝ} {f g h ψ : Velocity → ℝ} {v w : Velocity}
variable {P J : Pair → ℝ} {p : Pair} {μ ν : Measure Velocity}
variable {ρ : ℕ → Measure Velocity} {F : ℕ → Velocity → ℝ}
variable {H : Set Velocity} {S : Set Pair} {σ : Direction}

variable {ι : Type*} {m : ι → Measure Velocity} {d₀ : ι → ℝ} {G : ι → Velocity → ℝ}

theorem mixture_law [Countable ι] (hd : ∀ i, 0 ≤ d₀ i) (hm : ∀ i, Measurable (G i))
    (hp : ∀ i v, 0 ≤ G i v) (hs : ∀ v, Summable (fun i => d₀ i * G i v))
    (he : ∀ i, velocityLaw (G i) = m i) :
    velocityLaw (fun v => ∑' i, d₀ i * G i v) = mixture d₀ m := by
  ext H hH
  rw [mixture, Measure.sum_apply _ hH, velocityLaw, withDensity_apply _ hH]
  have h (v : Velocity) : ENNReal.ofReal (∑' i, d₀ i * G i v) =
      ∑' i, ENNReal.ofReal (d₀ i) * ENNReal.ofReal (G i v) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (hd i) (hp i v)) (hs v)]
    exact tsum_congr fun i => ENNReal.ofReal_mul (hd i)
  simp_rw [h]
  rw [lintegral_tsum (fun i =>
    (measurable_const.mul (hm i).ennreal_ofReal).aemeasurable)]
  apply tsum_congr
  intro i
  rw [lintegral_const_mul _ (hm i).ennreal_ofReal, Measure.smul_apply, smul_eq_mul,
    ← he i, velocityLaw, withDensity_apply _ hH]

theorem mix_ceiling [Fintype ι] (hd : ∀ i, 0 ≤ d₀ i) (hs : HasSum d₀ 1)
    (hc : 0 < C) (ha : 0 < a) (hg : ∀ i, Ceiling (G i) C a) :
    Ceiling (fun v => ∑' i, d₀ i * G i v) C a := by
  refine ⟨by simp_rw [tsum_fintype]; exact Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (hg i).measurable,
    fun v => tsum_nonneg fun i => mul_nonneg (hd i) ((hg i).nonneg v),hc,ha,?_⟩
  intro v
  have h : (∑ i, d₀ i) = 1 := (hasSum_fintype d₀).unique hs
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left ((hg i).upper v) (hd i)).trans_eq ?_
  rw [← Finset.sum_mul,h,one_mul]

end Uniformization.Local

end FengWangKac.Boltzmann
