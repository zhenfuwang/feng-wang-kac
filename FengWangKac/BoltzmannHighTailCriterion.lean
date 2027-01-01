import FengWangKac.BoltzmannHighTailDuration

/-! # A single subsequence of weak distribution estimates detects regularity -/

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

/-- The window and the subsequence may depend on T. -/
def Test (u : ℝ → Velocity → ℝ) (T A p₀ : ℝ) : Prop :=
  ∃ U ∈ Ico (0:ℝ) T, ∃ X : ℝ, ∃ᶠ δ in 𝓝[>] (0:ℝ),
    volume.real (bad u T U A p₀ δ)/δ ≤ X

theorem of_regular (ht : 0 < T) (h : LocallyBounded u T) (hA : 0 < A) (p₀ : ℝ) :
    Test u T A p₀ := by
  obtain ⟨d,hd,R,hR,hr⟩ := h
  let U := max 0 (T-d)
  have hu : U ∈ Ico (0:ℝ) T := ⟨le_max_left _ _,max_lt ht (sub_lt_self _ hd)⟩
  refine ⟨U,hu,0,Eventually.frequently ?_⟩
  have hp : 0 < (1/R)^A := by positivity
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds hp)] with δ hδ hδ'
  change 0 < δ at hδ
  have hq : δ^A⁻¹ ≤ 1/R :=
    (Real.rpow_le_rpow hδ.le (le_of_lt hδ') (inv_pos.mpr hA).le).trans_eq
      (Real.rpow_rpow_inv (by positivity) hA.ne')
  have hz : bad u T U A p₀ δ = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro s ⟨hs,M,hM,hh⟩
    have hw : R ≤ M := by
      refine le_trans ?_ hM
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact (le_div_iff₀ hR).mp hq
    have hv := hr s (by
      rw [mem_ball,Real.dist_eq,abs_lt]
      exact ⟨by linarith only [hs.1,show T-d ≤ U from le_max_right _ _],
        by linarith only [hs.2,hd]⟩)
    have he : volume {v | M < u s v} = 0 := by
      have hy := hv.mono (fun _ he => not_lt.mpr (he.trans hw))
      simpa only [not_not] using ae_iff.mp hy
    rw [Measure.real,he,ENNReal.toReal_zero,mul_zero] at hh
    exact (Real.rpow_nonneg hδ.le _).not_gt hh
  simp [hz]

theorem test_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hT : 0 < T)
    (hp : 1 < p₀*index γ) :
    Test u T (-γ-2) p₀ ↔ LocallyBounded u T := by
  obtain ⟨P₂⟩ := regime S.soft hb.exponent.1 hc
  refine ⟨?_,fun h => of_regular hT h P₂.pos p₀⟩
  rintro ⟨U,hu,X,hx⟩
  by_contra hh
  have hd := divergence hl hb P₂ hc hT hh hp hu.2
  obtain ⟨δ,hδ,hδ'⟩ := (hx.and_eventually (hd.eventually (eventually_gt_atTop X))).exists
  exact hδ.not_gt hδ'

end HighTail
end FengWangKac.Boltzmann.Continuation.Viscosity
