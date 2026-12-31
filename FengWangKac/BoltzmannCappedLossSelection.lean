import FengWangKac.BoltzmannCappedLossSlice

/-! # Selection of a regular time from integrated averages along a subsequence -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CappedLoss
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}

open LocalMass LocalMass.Interior LocalMass.Kato
open MassTime (radius_pos radius_one twice)
variable {P₂ : ℕ → ℝ → ℝ} {W₂ : ℕ → ℝ}
open Partial Partial.Smoothing CapMass CriticalTrace

open Partial.Smoothing

theorem sum_mono (hl : S.Limit φ u) (hs : 0 ≤ s) (hr : s ≤ r) (ht : t ≤ T) (n : ℕ) :
    sumCost (charge u γ) r t n ≤ sumCost (charge u γ) s T n := by
  have hh := bills hl hs T
  exact Finset.sum_le_sum fun i _ => setIntegral_mono_set (hh.integrable i) (hh.nonneg i)
    (Eventually.of_forall fun _ hx => Ioc_subset_Ioc hr ht hx)

theorem partial_integral (hl : S.Limit φ u) (hs : 0 ≤ s) (n : ℕ) (T : ℝ) :
    (∫ y in Ioc s T, partialCost u γ n y) = sumCost (charge u γ) s T n :=
  integral_finset_sum _ fun i _ => ((bills hl hs T).integrable i).integrable

theorem select (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ ≤ -2) (hs : s ∈ Ico (0:ℝ) T)
    (h : ∃ᶠ n : ℕ in atTop, sumCost (charge u γ) s T n ≤ C*n) :
    ∃ t ∈ Ioc s T, LocallyBounded u t := by
  by_contra! he
  let M := max (C/(T-s)) 0 + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (le_max_right _ _) one_pos
  have hm : C < (T-s)*M := (div_lt_iff₀' (sub_pos.mpr hs.2)).mp
    ((le_max_left _ _).trans_lt (lt_add_one _))
  let U := fun (n : ℕ) y => partialCost u γ n y / (n:ℝ)
  let V := fun (n : ℕ) y => min (U n y) M
  have hi (n : ℕ) : Integrable (U n) (volume.restrict (Ioc s T)) :=
    ((bills hl hs.1 T).sum_int n).div_const _
  have hj : IntegrableOn (fun _ : ℝ => M) (Ioc s T) := integrableOn_const measure_Ioc_lt_top.ne
  have hv (n : ℕ) : Integrable (V n) (volume.restrict (Ioc s T)) :=
    (hi n).inf hj.integrable
  have hg : Expected (volume.restrict (Ioc s T)) (fun _ => M) C := by
    refine expected_frequently hv (fun n => ?_) ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact le_min (div_nonneg (Finset.sum_nonneg fun i _ =>
        charge_nonneg hl (hs.1.trans hy.1.le) i) (Nat.cast_nonneg _)) hM.le
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hy' : y ∈ singular u := ⟨hs.1.trans_lt hy.1,he y hy⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [singular_cost hl hb hc hy' hM.le,eventually_gt_atTop (0:ℕ)] with n hn hp
      exact (min_eq_right ((le_div_iff₀ (Nat.cast_pos.mpr hp : (0:ℝ) < n)).mpr hn.le)).symm
    refine (h.and_eventually (eventually_gt_atTop (0:ℕ))).mono fun n hn => ?_
    refine (integral_mono (hv n) (hi n) (fun _ => min_le_left _ _)).trans ?_
    unfold U
    rw [integral_div,partial_integral hl hs.1]
    exact (div_le_iff₀ (Nat.cast_pos.mpr hn.2 : (0:ℝ) < n)).mpr hn.1
  have hk := hg.le
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hs.2.le,smul_eq_mul] at hk
  exact hm.not_ge hk

end CappedLoss
end FengWangKac.Boltzmann.Continuation.Viscosity
