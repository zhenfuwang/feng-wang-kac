import FengWangKac.BoltzmannPeakSeriesDini

/-! # A criterion for singular times by integrability of the reciprocal height -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace PeakSeries
open Appendix.Regularized LocalMass LocalMass.Interior LocalMass.Kato
open Fisher Fisher.LocalCap
open Higher (basis)
open LogPeak MassTime
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ p q G z₁ z₂ : ℝ} {X₀ : ℕ → Velocity} {V₀ : ℕ → ℝ}

open Partial

theorem inverse_not_integrable (ht : s < T) :
    ¬ IntegrableOn (fun t => (T-t)⁻¹) (Ioo s T) := by
  intro h
  have hh := ((volume.measurePreserving_sub_left T).integrableOn_comp_preimage
    (Homeomorph.subLeft T).measurableEmbedding).mpr h
  have hi : IntegrableOn (fun t : ℝ => t^(-(1:ℝ))) (Ioo 0 (T-s)) := by
    have h₀ : (fun y => T-y) ⁻¹' Ioo s T = Ioo 0 (T-s) := by
      ext y
      simp only [mem_preimage,mem_Ioo]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    simpa only [Function.comp_def,h₀,sub_sub_cancel,Real.rpow_neg_one] using hh
  have he := (intervalIntegral.integrableOn_Ioo_rpow_iff (sub_pos.mpr ht)).mp hi
  norm_num at he

theorem divergence (ha : 0 < A) (hA : A < 1) (h : LocallyBounded u T) (hs : s < T) :
    ¬ IntegrableOn (test A T u) (Ioo s T) := by
  intro hi
  obtain ⟨d,hd,M,hM,hh⟩ := h
  let Z := max 1 M
  have hz : 0 < Z := one_pos.trans_le (le_max_left _ _)
  let y := max s (T-min d ((Z⁻¹)^A))
  have hy : y < T := max_lt hs (sub_lt_self _ (lt_min hd (by positivity)))
  apply inverse_not_integrable hy
  apply (hi.mono_set (Ioo_subset_Ioo (show s ≤ y from le_max_left _ _) le_rfl)).mono'
    (show Measurable (fun t => (T-t)⁻¹) by fun_prop).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht' := (max_lt_iff.mp ht.1).2
  have hp := sub_pos.mpr ht.2
  have h₀ : T-t < min d ((Z⁻¹)^A) := by linarith only [ht']
  have h₁ : t ∈ ball T d := by
    rw [mem_ball,dist_comm,Real.dist_eq,abs_of_pos hp]
    exact (lt_min_iff.mp h₀).1
  have hr : Z⁻¹ ≤ reciprocal (u t) := from_height (le_max_left 1 M)
    ((hh t h₁).mono fun _ hv => hv.trans (le_max_right _ _))
  have hw : 1 ≤ (reciprocal (u t))^A/(T-t) := (one_le_div hp).mpr
    ((lt_min_iff.mp h₀).2.le.trans (Real.rpow_le_rpow (by positivity) hr ha.le))
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hp.le),test,if_pos ht.2,← one_div]
  exact div_le_div_of_nonneg_right (Real.one_le_rpow hw
    (inv_nonneg.mpr (sub_nonneg.mpr hA.le))) hp.le

def FiniteTest (u : ℝ → Velocity → ℝ) (A T : ℝ) : Prop :=
  ∃ s ∈ Ico (0:ℝ) T, IntegrableOn (test A T u) (Ioo s T)

theorem detection (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) :
    FiniteTest u (-γ-2) T ↔ T ∈ Partial.singular u := by
  constructor
  · rintro ⟨s,hs,hi⟩
    exact ⟨ht,fun h => divergence (by linarith only [hc,hb.exponent.1])
      (by linarith only [S.soft.1]) h hs.2 hi⟩
  intro hh
  obtain ⟨d,hd,_,he⟩ := dini hl hb hc
  exact ⟨_,⟨le_max_left _ _,max_lt ht (sub_lt_self _ hd)⟩,(he _ hh).integrable⟩

end PeakSeries
end FengWangKac.Boltzmann.Continuation.Viscosity
