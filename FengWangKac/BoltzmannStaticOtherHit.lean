import FengWangKac.BoltzmannStaticProjection

/-! # Orthogonality to a mark on another particle under the product law -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Packets.Static
open JointEntropyPair Sharp Sharp.Rosenthal Sums Matching

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ l D c C a A L B K M R α r s t d δ ε : ℝ}
variable {f g : Velocity → ℝ} {μ : Measure Velocity} {H P Q : Set Velocity}
variable {V : Configuration n} {S U : Set (Configuration n)} {F G : Configuration n → ℝ}
variable {p : Pair} {E : Set Pair} {J : Pair → ℝ} {σ : Direction} {x : Attempt n}

variable [IsProbabilityMeasure μ]

theorem one_other (hh : MeasurableSet H) (h : i ≠ k)
    (hg : Expected μ g L) :
    Expected (law μ n) (fun V => g (V k) * mark H (V i)) (L * μ.real H) := by
  have hh' : Integrable (mark H) μ :=
    Integrable.of_bound (mark_meas hh).aestronglyMeasurable _ (ae_of_all _ (mark_norm _))
  have hi : Integrable (fun p : Pair => g p.1 * mark H p.2) (μ.prod μ) :=
    hg.integrable.mul_prod hh'
  have hp := pair_law h.symm μ
  refine ⟨hp.integrable_comp_of_integrable hi,?_⟩
  refine (pull_integral hp hi).le.trans ?_
  rw [integral_prod_mul,mark_mean hh]
  exact mul_le_mul_of_nonneg_right hg.le measureReal_nonneg

theorem two_gain_point (K : ℝ) (H : Set Velocity) (k : Fin n)
    (V : Configuration n) (ht : 0 ≤ t) :
    weight K H V * t ≤ t + ∑ i ∈ Finset.univ.erase k, t * mark H (V i) := by
  have hp (i : Fin n) : 0 ≤ t * mark H (V i) := mul_nonneg ht (mark_nonneg _ _)
  have hs := Finset.sum_nonneg (s := Finset.univ.erase k) (fun i _ => hp i)
  unfold weight
  by_cases hv : V ∈ lowEnergy K n
  · rw [indicator_of_mem hv]
    by_cases h : V ∈ two H n
    · obtain ⟨i,hik,hi⟩ := two_other h k
      have hu := Finset.single_le_sum (f := fun i => t*mark H (V i))
        (fun i _ => hp i) (Finset.mem_erase.mpr ⟨hik,Finset.mem_univ _⟩)
      dsimp only at hu
      rw [show mark H (V i) = 1 from indicator_of_mem hi _,mul_one] at hu
      rw [boost_mem h,two_mul]
      exact add_le_add le_rfl hu
    rw [boost_out h,one_mul]
    exact le_add_of_nonneg_right hs
  rw [indicator_of_notMem hv,zero_mul]
  exact add_nonneg ht hs

theorem two_gain (hh : MeasurableSet H) (k : Fin n) (K : ℝ)
    (hg : Expected μ g L) (hp : ∀ v, 0 ≤ g v) (hL : 0 ≤ L) :
    Expected (law μ n) (fun V => weight K H V * g (V k)) (L+n*(L*μ.real H)) := by
  have hi := (eval_law μ k).integrable_comp_of_integrable hg.integrable
  have hu : Expected (law μ n) (fun V => g (V k)) L :=
    ⟨hi,(pull_integral (eval_law μ k) hg.integrable).trans_le hg.le⟩
  have hx := hu.add (Expected.sum (u := fun i V => g (V k) * mark H (V i))
    (b := fun _ => L * μ.real H) (Finset.univ.erase k)
    (fun _ h => one_other hh (Finset.mem_erase.mp h).1 hg))
  have ht : Integrable (fun V => weight K H V * g (V k)) (law μ n) :=
    hi.bdd_mul (weight_meas hh K n).aestronglyMeasurable
      ⟨2,fun V => (Real.norm_of_nonneg (weight_bounds K H V).1).trans_le (weight_bounds K H V).2⟩
  refine ⟨ht,((integral_mono ht hx.integrable fun V =>
    two_gain_point _ _ _ _ (hp _)).trans hx.le).trans ?_⟩
  rw [Finset.sum_const,nsmul_eq_mul]
  have hc : (Finset.univ.erase k).card ≤ n :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hc) (mul_nonneg hL measureReal_nonneg))

end Packets.Static

end FengWangKac.Boltzmann
