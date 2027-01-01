import FengWangKac.BoltzmannPeakSeriesClock

/-! # A measurable reciprocal of the essential height, including unbounded slices -/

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

def candidates (f : Velocity → ℝ) :=
  {a : ℝ | a ≤ 1 ∧ ∀ᵐ v ∂volume, a ≤ (max 1 (f v))⁻¹}

/-- The reciprocal of the essential height, with the height floored at one.
It takes the value zero on an unbounded slice. -/
def reciprocal (f : Velocity → ℝ) := sSup (candidates f)

theorem candidates_zero (f : Velocity → ℝ) : 0 ∈ candidates f :=
  ⟨zero_le_one,ae_of_all _ fun _ => inv_nonneg.mpr (le_max_of_le_left zero_le_one)⟩

theorem candidates_bdd (f : Velocity → ℝ) : BddAbove (candidates f) :=
  ⟨1,fun _ h => h.1⟩

theorem reciprocal_nn (f : Velocity → ℝ) : 0 ≤ reciprocal f :=
  le_csSup (candidates_bdd f) (candidates_zero f)

theorem reciprocal_mem (f : Velocity → ℝ) : reciprocal f ∈ candidates f := by
  have he : (candidates f).Nonempty := ⟨0,candidates_zero f⟩
  obtain ⟨a,_,ha,hh⟩ := exists_seq_tendsto_sSup he (candidates_bdd f)
  refine ⟨csSup_le he (fun _ h => h.1),?_⟩
  filter_upwards [ae_all_iff.mpr (fun n => (hh n).2)] with v hv
  exact le_of_tendsto' ha hv

theorem le_reciprocal : a ≤ reciprocal f ↔ a ∈ candidates f := by
  have h := reciprocal_mem f
  exact ⟨fun ha => ⟨ha.trans h.1,h.2.mono fun _ hv => ha.trans hv⟩,
    le_csSup (candidates_bdd f)⟩

theorem reciprocal_meas (hu : Measurable (Function.uncurry u)) :
    Measurable (fun t => reciprocal (u t)) := by
  apply measurable_of_Iio
  intro a
  let E := {z : ℝ × Velocity | ¬ a ≤ (max 1 (u z.1 z.2))⁻¹}
  have he : MeasurableSet E :=
    (measurableSet_le measurable_const ((measurable_const.max hu).inv)).compl
  have hm := measurable_measure_prodMk_left (ν := (volume : Measure Velocity)) he
  have hh : MeasurableSet {t : ℝ | a ≤ 1 ∧ volume (Prod.mk t ⁻¹' E) = 0} :=
    by
      by_cases ha : a ≤ 1
      · simp only [ha,true_and]
        exact hm (measurableSet_singleton 0)
      simp [ha]
  convert hh.compl using 1
  ext t
  simp only [mem_preimage,mem_Iio,mem_compl_iff,mem_setOf_eq,← not_le,le_reciprocal]
  rw [candidates,mem_setOf_eq,ae_iff]
  rfl

theorem from_height (hM : 1 ≤ M) (h : ∀ᵐ v, f v ≤ M) : M⁻¹ ≤ reciprocal f :=
  le_reciprocal.mpr ⟨inv_le_one_of_one_le₀ hM,h.mono fun _ hv =>
    inv_anti₀ (one_pos.trans_le (le_max_left _ _)) (max_le hM hv)⟩

theorem to_height (hf : 0 < reciprocal f) : ∀ᵐ v, f v ≤ (reciprocal f)⁻¹ := by
  filter_upwards [(reciprocal_mem f).2] with v hv
  exact (le_max_right _ _).trans ((le_inv_comm₀ (one_pos.trans_le (le_max_left _ _)) hf).mpr hv)

theorem reciprocal_zero (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hT : 0 < T) : reciprocal (u T) = 0 ↔ T ∈ Partial.singular u := by
  refine ⟨fun h => ⟨hT,?_⟩,fun ht => le_antisymm (not_lt.mp fun hp => ht.2 ?_)
    (reciprocal_nn _)⟩
  · intro ht
    obtain ⟨M,_,hm⟩ := (Superlevel.regular_height_iff hl hb hc.le hT).mp ht
    have hx := from_height (le_max_left 1 M) (hm.mono fun _ hv => hv.trans (le_max_right _ _))
    rw [h] at hx
    exact (inv_pos.mpr (one_pos.trans_le (le_max_left 1 M))).not_ge hx
  exact (Superlevel.regular_height_iff hl hb hc.le hT).mpr
    ⟨_,(inv_pos.mpr hp).le,to_height hp⟩

end PeakSeries
end FengWangKac.Boltzmann.Continuation.Viscosity
