import FengWangKac.BoltzmannPeakSeriesDivergence

/-! # Uniform summation of the truncated potentials along arbitrary moving centers -/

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

theorem stack_limit (hl : S.Limit φ u) (ht : 0 ≤ t)
    (hp : 1 < p) (hu : 2*p < 3) (X : ℕ → Velocity) (n : ℕ) :
    Expected volume (stack (u t) (2*p) X n) (constant p*information f) := by
  have he (k) : Expected volume (stack (S.path (φ k) t) (2*p) X n)
      (constant p*information f) := by
    obtain ⟨_,_,_,_,_,hf⟩ := S.slice (φ k) ht
    exact (smooth hf hp hu X n).trans (mul_le_mul_of_nonneg_left
      (S.information _ ht) (constant_pos hp hu).le)
  refine expected_limit he ?_ ?_
  · intro k v
    obtain ⟨_,_,_,_,_,hf⟩ := S.slice (φ k) ht
    exact stack_nn ⟨(Appendix.slice_c1 hf).continuous.measurable,fun v => (hf.density.pos v).le,
      hf.density.integrable,hf.density.mass⟩ _ _ _ _
  filter_upwards [hl.pointwise t ht] with v hv
  unfold stack Interior.cut
  exact tendsto_finset_sum _ fun i _ => (hv.mul_const _).const_mul _

theorem moving (hl : S.Limit φ u) (ht : 0 ≤ t) (hk : 2 < κ) (hu : κ < 3)
    (X : ℕ → Velocity) (n : ℕ) :
    (∑ i ∈ Finset.range n, (MassTime.radius i)^(κ-2) *
      pressure (u t) (MassTime.radius i) κ (X i)) ≤ constant (κ/2)*information f := by
  have he := (stack_limit hl ht (by linarith : 1 < κ/2) (by linarith) X n).le
  have hp : 0 < κ := by linarith
  unfold stack at he
  rw [show 2*(κ/2) = κ by ring,integral_finset_sum] at he
  · simpa only [integral_const_mul,pressure] using he
  intro i _
  exact (cut_int (hl.density t ht) hp (MassTime.radius_pos i) (X i)).const_mul _

def peak (f : Velocity → ℝ) (κ : ℝ) (n : ℕ) :=
  ⨆ x, pressure f (MassTime.radius n) κ x

theorem peak_bound (hf : Density f) (hk : 0 < κ) (n : ℕ) :
    BddAbove (range (pressure f (MassTime.radius n) κ)) := by
  have hr := MassTime.radius_pos n
  refine ⟨(MassTime.radius n)^(-κ),?_⟩
  rintro _ ⟨x,rfl⟩
  refine (integral_mono (cut_int hf hk hr x) (hf.integrable.const_mul _) (fun v =>
    cut_inside hf hk hr (le_max_left _ _))).trans_eq ?_
  rw [integral_const_mul,hf.mass,mul_one]

theorem peak_budget (hf : Density f) (hk : 0 < κ) (n : ℕ) :
    Budget f (MassTime.radius n) κ (peak f κ n) :=
  fun x => le_ciSup (peak_bound hf hk n) x

theorem peak_nn (hf : Density f) (hk : 0 < κ) (n : ℕ) : 0 ≤ peak f κ n :=
  (integral_nonneg (cut_nn hf 0 κ (MassTime.radius n))).trans (peak_budget hf hk n 0)

theorem choice (hf : Density f) (hk : 0 < κ) (n : ℕ) :
    ∃ x, peak f κ n ≤ 2*pressure f (MassTime.radius n) κ x := by
  rcases (peak_nn hf hk n).eq_or_lt with h|h
  · exact ⟨0,h.symm.trans_le (mul_nonneg zero_le_two (integral_nonneg (cut_nn hf _ _ _)))⟩
  by_contra! hh
  have he : peak f κ n ≤ peak f κ n/2 := ciSup_le fun x => by linarith only [hh x]
  linarith

end PeakSeries
end FengWangKac.Boltzmann.Continuation.Viscosity
