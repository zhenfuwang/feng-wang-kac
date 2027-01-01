import FengWangKac.BoltzmannHighTailDouble
import FengWangKac.BoltzmannHighTailPrice

/-! # From a clipped estimate to an uncapped, integrable loss majorant -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace HighTail
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}

def bill (f : Velocity → ℝ) (γ M : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, price γ (2^i*M) (tail (2^i*M) f)

/-- All finite partial sums suffice. No summability assumption at other times is needed. -/
def Profile (f : Velocity → ℝ) (γ M X : ℝ) : Prop :=
  ∀ n : ℕ, bill f γ M n ≤ X

theorem bill_nonneg (hM : 0 < M) (γ : ℝ) (f : Velocity → ℝ) (n : ℕ) :
    0 ≤ bill f γ M n :=
  Finset.sum_nonneg fun _ _ => price_nonneg _ (by positivity) (tail_nn _ _)

theorem iterate (hl : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ T) (hM : 0 < M)
    (hh : CappedLoss.Majorant u γ (2*M) s T Z₀) (hx : Profile (u s) γ M X)
    (he : 2*b.betaTwo*((∫ y in Ioc s T, Z₀ y)+(T-s)*X) < log 2) (n : ℕ) :
    CappedLoss.Majorant u γ (2*(2^n*M)) s T (fun y => Z₀ y + bill (u s) γ M n) := by
  induction n with
  | zero => simpa [bill] using hh
  | succ n ih =>
    have hv : 2*b.betaTwo*(∫ y in Ioc s T, (Z₀ y + bill (u s) γ M n)) < log 2 := by
      rw [cost ht hh.integrable]
      have hp := b.second_pos
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (add_le_add_left (mul_le_mul_of_nonneg_left (hx n) (sub_nonneg.mpr ht)) _) (by positivity)) he
    refine ⟨hh.integrable.add (integrable_const _),?_,?_⟩
    · filter_upwards [hh.nonneg] with y hy
      exact add_nonneg hy (bill_nonneg hM _ _ _)
    filter_upwards [ih.bound,ae_restrict_mem measurableSet_Ioc] with t hb ht'
    have hd := double hl hs (Ioc_subset_Icc_self ht') (by positivity : 0 < 2^n*M) ih hv
    rw [pow_succ',mul_assoc (2:ℝ) (2^n),bill,Finset.sum_range_succ,← add_assoc]
    exact raise (hl.density _ (hs.trans ht'.1.le)) S.soft (by positivity) hb hd

theorem propagate (hl : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ T) (hM : 0 < M)
    (hh : CappedLoss.Majorant u γ (2*M) s T Z₀) (hx : Profile (u s) γ M X)
    (he : 2*b.betaTwo*((∫ y in Ioc s T, Z₀ y)+(T-s)*X) < log 2) :
    IntegralLoss.Majorant u γ s T (fun y => Z₀ y + X) := by
  refine ⟨hh.integrable.add (integrable_const _),?_,?_⟩
  · filter_upwards [hh.nonneg] with t ht'
    exact add_nonneg ht' ((bill_nonneg hM _ _ 0).trans (hx 0))
  have ha := ae_all_iff.mpr (fun n => (iterate hl hs ht hM hh hx he n).bound)
  filter_upwards [ha,ae_restrict_mem measurableSet_Ioc] with t hu ht'
  refine uncap (hl.density _ (hs.trans ht'.1.le)) hM (fun n v => ?_)
  exact (hu n v).trans (add_le_add_left (hx n) _)

theorem regular (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ ≤ -2) (hs : s ∈ Ico (0:ℝ) T) (hM : 0 < M)
    (hh : CappedLoss.Majorant u γ (2*M) s T Z₀) (hx : Profile (u s) γ M X)
    (he : 2*b.betaTwo*((∫ y in Ioc s T, Z₀ y)+(T-s)*X) < log 2) :
    LocallyBounded u T :=
  (IntegralLoss.left_iff hl hb hc (hs.1.trans_lt hs.2)).mp
    ⟨s,hs,_,propagate hl hs.1 hs.2.le hM hh hx he⟩

end HighTail
end FengWangKac.Boltzmann.Continuation.Viscosity
