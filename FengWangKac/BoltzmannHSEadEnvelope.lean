import FengWangKac.BoltzmannHSEacMoving
import FengWangKac.BoltzmannHSEabLimit

/-! # The largest mass on balls at a fixed radius -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open Fisher.LocalCap Fisher.LocalCap.Nested.Endpoint
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

def envelope (m α r : ℝ) (f : Velocity → ℝ) :=
  sSup ((fun x => series f α x r) '' closedBall 0 m)

theorem set_bounded (hi : Integrable f) (m α : ℝ) (hr : 0 < r) :
    BddAbove ((fun x => series f α x r) '' closedBall 0 m) := by
  refine ⟨r^(-α) * (∫ v, |f v|),?_⟩
  rintro z ⟨x,hx,rfl⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (setIntegral_le_integral (s := closedBall x r) hi.abs (ae_of_all _ fun _ => abs_nonneg _))
  exact integral_mono hi.integrableOn hi.abs.integrableOn fun _ => le_abs_self _

theorem at_le (hi : Integrable f) (α : ℝ) (hr : 0 < r) (hx : ‖x‖ ≤ m) :
    series f α x r ≤ envelope m α r f :=
  le_csSup (set_bounded hi _ _ hr) ⟨x,mem_closedBall.mpr (by rwa [dist_zero_right]),rfl⟩

theorem sup_le (hm : 0 ≤ m) (h : ∀ x, ‖x‖ ≤ m → series f α x r ≤ K) :
    envelope m α r f ≤ K := by
  refine csSup_le ⟨_,0,mem_closedBall_self hm,rfl⟩ ?_
  rintro z ⟨x,hx,rfl⟩
  exact h x (by simpa only [mem_closedBall,dist_zero_right] using hx)

theorem envelope_nn (hm : 0 ≤ m) (hi : Integrable f) (hf : ∀ v, 0 ≤ f v)
    (α : ℝ) (hr : 0 < r) : 0 ≤ envelope m α r f :=
  (series_pos hf α 0 r hr).trans (at_le hi α hr (by rwa [norm_zero]))

theorem sum_bound (hm : 0 ≤ m) (hs : 0 < s) (h : Stack (series f α) m n K) :
    ∑ i ∈ Finset.range n, envelope m α (scale s i) f ≤ K := by
  by_contra! he
  let U := ∑ i ∈ Finset.range n, envelope m α (scale s i) f
  let ε := (U-K)/(n+1)
  have hε : 0 < ε := div_pos (sub_pos.mpr he) (by positivity)
  have hb (i : ℕ) : ∃ x, ‖x‖ ≤ m ∧
      envelope m α (scale s i) f ≤ series f α x (scale s i) + ε := by
    by_contra! hh
    have ht := sup_le (α := α) (r := scale s i) (f := f) hm
      (K := envelope m α (scale s i) f-ε) fun x hx => (le_sub_iff_add_le.mpr (hh x hx).le)
    linarith
  choose ξ hξ hx using hb
  have ht := (Finset.sum_le_sum fun i (_ : i ∈ Finset.range n) => hx i).trans
    ((Finset.sum_add_distrib).trans_le (add_le_add (h s hs ξ hξ) le_rfl))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at ht
  have hd : ε*(n+1) = U-K := div_mul_cancel₀ _ (by positivity)
  change U ≤ _ at ht
  linarith

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
