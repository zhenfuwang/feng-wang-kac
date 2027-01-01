import FengWangKac.BoltzmannLeftPeakAmplification

/-! # The Type II alternative at each positive time -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LeftPeak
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

/-- The rescaled essential height tends to infinity from the left.
Quantifying over all finite majorants includes unbounded slices. -/
def TypeII (u : ℝ → Velocity → ℝ) (A T : ℝ) : Prop :=
  ∀ H > (0:ℝ), ∃ d > (0:ℝ), ∀ s ∈ Ioo (T-d) T, ∀ Z > (0:ℝ),
    (∀ᵐ v, u s v ≤ Z) → H < (T-s)*Z^A

theorem singular (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hT : 0 < T) (h : ¬ LocallyBounded u T) :
    TypeII u (-γ-2) T := by
  obtain ⟨P₂⟩ := regime S.soft hb.exponent.1 hc
  let A := -γ-2
  have hA : 0 < A := P₂.pos
  intro H hH
  obtain ⟨r₀,hr₀,hh⟩ := exclusion hl hb P₂ hc hT h hH one_pos
  refine ⟨min T (H*r₀^A),by positivity,fun s hs Z hZ hu => ?_⟩
  have ht : 0 ≤ s := by linarith only [hs.1,min_le_left T (H*r₀^A)]
  have hd : (T-s)/H < r₀^A := (div_lt_iff₀' hH).mpr (by
    linarith only [hs.1,min_le_right T (H*r₀^A)])
  let r := ((T-s)/H)^A⁻¹
  have hp := div_pos (sub_pos.mpr hs.2) hH
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < r₀ := (Real.rpow_lt_rpow hp.le hd (inv_pos.mpr hA)).trans_eq
    (Real.rpow_rpow_inv hr₀.le hA.ne')
  have he : r^A = (T-s)/H := Real.rpow_inv_rpow hp.le hA.ne'
  have he' : T-s = H*r^A := by rw [he,mul_div_cancel₀ _ hH.ne']
  have hg : 1/r < Z := by
    by_contra! hz
    exact hh r ⟨hr,hr'⟩ s ⟨ht,hs.2.le⟩ he'.le (hu.mono fun _ hv => hv.trans hz)
  have hb' := Real.rpow_lt_rpow (by positivity) hg hA
  have hw := mul_lt_mul_of_pos_left hb' (sub_pos.mpr hs.2)
  refine lt_of_eq_of_lt ?_ hw
  rw [one_div,Real.inv_rpow hr.le,he']
  field_simp

theorem regular (h : LocallyBounded u T) (A : ℝ) : ¬ TypeII u A T := by
  obtain ⟨δ,hδ,M,hM,hh⟩ := h
  intro ht
  obtain ⟨d,hd,h⟩ := ht (δ*M^A) (by positivity)
  obtain ⟨s,hs,ht'⟩ := exists_between (show T-min δ d < T from sub_lt_self _ (lt_min hδ hd))
  have he : T-s < min δ d := by linarith only [hs]
  have hu : s ∈ ball T δ := by
    rw [mem_ball,dist_comm,Real.dist_eq,abs_of_pos (sub_pos.mpr ht')]
    exact (lt_min_iff.mp he).1
  have hw := h s ⟨by linarith only [(lt_min_iff.mp he).2],ht'⟩ M hM (hh s hu)
  exact hw.not_ge (mul_le_mul_of_nonneg_right (lt_min_iff.mp he).1.le (by positivity))

theorem type_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hT : 0 < T) :
    TypeII u (-γ-2) T ↔ ¬ LocallyBounded u T :=
  ⟨fun h h' => regular h' _ h,singular hl hb hc hT⟩

/-- Just one sequence with bounded rescaled heights suffices. -/
theorem sequence_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hT : 0 < T) :
    LocallyBounded u T ↔ ∃ H > (0:ℝ), ∀ d > (0:ℝ), ∃ s ∈ Ioo (T-d) T,
      ∃ Z > (0:ℝ), (∀ᵐ v, u s v ≤ Z) ∧ (T-s)*Z^(-γ-2) ≤ H := by
  rw [← not_iff_not,← type_iff hl hb hc hT]
  unfold TypeII
  push Not
  rfl

end LeftPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
