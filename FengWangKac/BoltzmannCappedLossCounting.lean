import FengWangKac.BoltzmannCappedLossEvery

/-! # Counting singular times using time integrals of maximal ball masses -/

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

theorem sum_add (hl : S.Limit φ u) (hs : 0 ≤ s) (hr : r ∈ Icc s T) (n : ℕ) :
    sumCost (charge u γ) s r n + sumCost (charge u γ) r T n =
      sumCost (charge u γ) s T n := by
  unfold sumCost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1).mpr
    ((bills hl hs r).integrable i)
  have h₂ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.2).mpr
    ((bills hl (hs.trans hr.1) T).integrable i)
  rw [← intervalIntegral.integral_of_le hr.1,← intervalIntegral.integral_of_le hr.2,
    ← intervalIntegral.integral_of_le (hr.1.trans hr.2)]
  exact intervalIntegral.integral_add_adjacent_intervals h₁ h₂

theorem counting (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ ≤ -2) (hK : K < threshold b γ) (hs : 0 ≤ s) (F : Finset ℝ)
    (hF : ∀ t ∈ F, t ∈ Ioc s T ∧ t ∈ singular u) :
    ∀ᶠ n : ℕ in atTop, K*F.card*n ≤ sumCost (charge u γ) s T n := by
  classical
  induction F using Finset.induction_on_min generalizing s with
  | h0 =>
    refine Eventually.of_forall fun n => ?_
    rw [Finset.card_empty,Nat.cast_zero,mul_zero,zero_mul]
    exact Finset.sum_nonneg fun i _ => integral_nonneg_of_ae ((bills hl hs T).nonneg i)
  | @step t F ht ih =>
    obtain ⟨ht',ht''⟩ := hF t (Finset.mem_insert_self _ _)
    have h₁ := every_concentration hl hb hc (show s ∈ Ico (0:ℝ) t from ⟨hs,ht'.1⟩)
      ht'' hK
    have h₂ := ih (hs.trans ht'.1.le) (fun y hy => by
      obtain ⟨hy',hy''⟩ := hF y (Finset.mem_insert_of_mem hy)
      exact ⟨⟨ht y hy,hy'.2⟩,hy''⟩)
    filter_upwards [h₁,h₂] with n ha hb'
    have hne : t ∉ F := fun h => (ht t h).false
    rw [Finset.card_insert_of_notMem hne,Nat.cast_add,Nat.cast_one,
      ← sum_add hl hs (Ioc_subset_Icc_self ht')]
    linarith only [ha,hb']

theorem count_le (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ ≤ -2) (hs : 0 ≤ s)
    (h : ∃ᶠ n : ℕ in atTop, sumCost (charge u γ) s T n ≤ C*n)
    (F : Finset ℝ) (hF : ∀ t ∈ F, t ∈ Ioc s T ∧ t ∈ singular u) :
    threshold b γ*F.card ≤ C := by
  have hh (K : ℝ) (hk : K < threshold b γ) : K*F.card ≤ C := by
    obtain ⟨n,hn,hn',hp⟩ := (h.and_eventually
      ((counting hl hb hc hk hs F hF).and (eventually_gt_atTop (0:ℕ)))).exists
    exact le_of_mul_le_mul_right (hn'.trans hn) (Nat.cast_pos.mpr hp)
  by_cases he : F.card = 0
  · simpa [he] using hh 0 (threshold_pos b S.soft)
  have hp : 0 < (F.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero he)
  by_contra! hg
  obtain ⟨K,hK,hK'⟩ := exists_between ((div_lt_iff₀ hp).mpr hg)
  exact ((div_lt_iff₀ hp).mp hK).not_ge (hh K hK')

theorem finite_singular (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ ≤ -2) (hs : 0 ≤ s)
    (h : ∃ᶠ n : ℕ in atTop, sumCost (charge u γ) s T n ≤ C*n) :
    (Ioc s T ∩ singular u).Finite ∧
    threshold b γ*(Ioc s T ∩ singular u).ncard ≤ C := by
  classical
  have hp := threshold_pos b S.soft
  have hf : (Ioc s T ∩ singular u).Finite := by
    by_contra he
    obtain ⟨N,hN⟩ := exists_nat_gt (C/threshold b γ)
    obtain ⟨F,hF,hc'⟩ := Set.Infinite.exists_subset_card_eq he N
    have hh := count_le hl hb hc hs h F (fun _ hx => hF hx)
    rw [hc'] at hh
    exact ((div_lt_iff₀' hp).mp hN).not_ge hh
  refine ⟨hf,?_⟩
  rw [Set.ncard_eq_toFinset_card _ hf]
  exact count_le hl hb hc hs h _ (fun _ hx => hf.mem_toFinset.mp hx)

end CappedLoss
end FengWangKac.Boltzmann.Continuation.Viscosity
