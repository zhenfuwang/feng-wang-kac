import FengWangKac.BoltzmannSharpGapCombine

/-! # Vanishing critical packing costs for the full compact singular set -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace SharpPeak
namespace Gaps
open Fisher.LocalCap Nested.Endpoint.Polynomial
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
open Peaks Smoothing
open Appendix.Regularized hiding height
variable {F B₀ : ℝ → ℝ}
variable {E₀ : Set ℝ} {U₁ U₂ V₁ : ℝ → ℝ} {F₀ : Finset ℝ} {a₀ a₁ a₂ b₀ b₁ X₀ : ℝ}

theorem fine (H : Balance γ ν₀ σ k) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hl : S.Limit φ u) (hT : 0 ≤ T) : Fine (singular u) (σ/ν₀) T := by
  have hp := (balanced H).p_pos
  have hs := H.positive
  have hn := H.angle.1
  have hd := sub_pos.mpr H.gap
  have he := sub_pos.mpr (H.gap.trans H.angle.2)
  let d := (ν₀-σ)/σ
  have hh : 0 < d := div_pos hd hs
  have ha : σ/ν₀*d = 1-σ/ν₀ := by
    unfold d
    field_simp
  obtain ⟨B₀,hm,_,hdrop,_⟩ := control (balanced H) hl hb
  have ht' : ∀ᵐ t ∂volume.restrict (Icc 0 T), 0 < height (version S φ t) := by
    filter_upwards [ae_regular H hb (version_limit hl) T] with t ht
    exact ((version_density hl ht.1.le).pos 0).trans_le
      (at_regular (smooth_version H hb hl) ht 0)
  refine combine hh ha ((div_lt_one hn).mpr H.gap) hT hm hdrop ?_ ?_ ?_
  · obtain ⟨_,_,hi⟩ := endpoint H hb hl
    refine (hi 0 T le_rfl hT).integrable.congr ?_
    filter_upwards [ht'] with t ht
    unfold reciprocal
    rw [← Real.rpow_mul ht.le]
    congr 1
    dsimp [d]
    field_simp
    linarith only [H.scale]
  · exact ht'.mono fun _ ht => Real.rpow_pos_of_pos ht _
  intro t ht
  unfold reciprocal
  rw [zero hl hb (by linarith [H.positive,H.sum]) ht,Real.zero_rpow (neg_neg_of_pos hp).ne]

theorem location (H : Balance γ ν₀ σ k) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hl : S.Limit φ u) :
    ∃ T > (0:ℝ), ∃ a > (0:ℝ), singular u ⊆ Icc a T ∧ Fine (singular u) (σ/ν₀) T := by
  have hc := TailRegularity.compact hl hb (by linarith [H.positive,H.sum])
  obtain ⟨M,hM⟩ := hc.bddAbove
  obtain ⟨a,ha,hh⟩ := Metric.isOpen_iff.mp hc.isClosed.isOpen_compl (x := 0)
    (show (0:ℝ) ∉ singular u from fun h => lt_irrefl _ h.1)
  refine ⟨max M 1,lt_max_of_lt_right one_pos,a,ha,fun t ht => ⟨?_,
    (hM ht).trans (le_max_left _ _)⟩,fine H hb hl (le_max_of_le_right zero_le_one)⟩
  by_contra! he'
  exact hh (show t ∈ ball (0:ℝ) a by simpa [Real.dist_eq,abs_of_pos ht.1]) ht

end Gaps
end SharpPeak
end FengWangKac.Boltzmann.Continuation.Partial
