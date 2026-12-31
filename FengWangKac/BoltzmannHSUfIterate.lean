import FengWangKac.BoltzmannHSUfNext

/-! # Iteration of the positive-time gain on nested time intervals -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
open Third
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

def Later (u : ℝ → Velocity → ℝ) (T : ℝ) (P : ℝ → (Velocity → ℝ) → Prop) : Prop :=
  ∀ τ > 0, ∃ M > 0, ∀ t ∈ Icc τ T, P M (u t)

structure Strong (u : ℝ → Velocity → ℝ) (T : ℝ) (d : ℕ) (α : ℝ) : Prop where
  exponent : α ∈ Ioo (0:ℝ) 1
  decay : ∀ k, Later u T (fun M => Holder k α M d)

theorem Strong.gain (h : Strong u T (d+2) α) (hu : LogSolution b γ u T c C a A L)
    (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D) :
    Later u T (Gain (d+2+2) (order (d+2) α + HigherOrder.gain ν₀)) := by
  intro τ hτ
  by_cases he : τ ≤ T
  · have hτ' := half_pos hτ
    obtain ⟨M,_,hm⟩ := h.decay 8 (τ/2) hτ'
    obtain ⟨_,_,hs⟩ := strip hu hγ hb.folded
    have ht : 0 ≤ T-τ/2 := by linarith
    have hs' := hs.shift hτ'.le ht (by linarith)
    have hi (r) (hr : r ∈ Icc 0 (T-τ/2)) : τ/2+r ∈ Icc (τ/2) T :=
      ⟨by linarith [hr.1],by linarith [hr.2]⟩
    have hg (r) (hr : r ∈ Icc 0 (T-τ/2)) :=
      (hu.slice _ (Icc_subset_Icc_left hτ'.le (hi r hr))).bounds
    obtain ⟨B,hB⟩ := barrier hb (hg 0 (left_mem_Icc.mpr ht)).lower_pos d M γ (T-τ/2) A
    obtain ⟨U,hU,hG⟩ := hB.temporal (Ioo_subset_Icc_self h.exponent) hb hγ
      (fun r hr => hm _ (hi r hr)) hg hs' hτ'
    refine ⟨U,hU,fun t ht => ?_⟩
    have ht' : t-τ/2 ∈ Icc (τ/2) (T-τ/2) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    simpa only [add_sub_cancel] using hG _ ht'
  exact ⟨1,one_pos,fun t ht => (he (ht.1.trans ht.2)).elim⟩

theorem Strong.increase (h : Strong u T (d+2) α) (hu : LogSolution b γ u T c C a A L)
    (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hμ : μ ∈ Ioo (0:ℝ) 1) (hi : μ < improved (d+2) ν₀ α) :
    Strong u T (d+2) μ := by
  obtain ⟨σ,hs,hs'⟩ := exists_between (lt_min hμ.2 hi)
  obtain ⟨n,hn⟩ := interpolation_index hs
  refine ⟨hμ,fun k τ hτ => ?_⟩
  obtain ⟨B,hB,hg⟩ := h.gain hu hγ hb τ hτ
  obtain ⟨M,hM,hm⟩ := h.decay (k*n+k) τ hτ
  exact ⟨_,hM.trans_le (charge_ge (k*n+k) hM.le (price_nonneg hM.le _ σ)),
    fun t ht => (hm t ht).improve (hg t ht) hb.exponent.1 h.exponent.2.le hB.le
      (lt_min_iff.mp hs').1 (lt_min_iff.mp hs').2.le hn⟩

theorem Strong.successor (h : Strong u T (d+2) α) (hu : LogSolution b γ u T c C a A L)
    (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hi : 1 < improved (d+2) ν₀ α) :
    ∃ μ, Strong u T (d+1+2) μ := by
  let σ := improved (d+2) ν₀ α - 1
  have hσ : 0 < σ := sub_pos.mpr hi
  have ht : stepSize (d+2) ν₀ ≤ 1 := by
    unfold stepSize
    rw [div_le_iff₀ (by positivity)]
    have hv := (gain_range hb.exponent).2
    linarith [Nat.cast_nonneg (α := ℝ) (d+2)]
  have ha : improved (d+2) ν₀ α ≤ 2 := by
    have hp := stepSize_pos hb.exponent.1 (d+2)
    exact (mul_le_of_le_one_right (by positivity) h.exponent.2.le).trans (by linarith)
  refine ⟨σ/2,⟨half_pos hσ,by unfold σ; linarith⟩,fun k τ hτ => ?_⟩
  obtain ⟨n,hn⟩ := next_index hσ k
  obtain ⟨B,hB,hg⟩ := h.gain hu hγ hb τ hτ
  obtain ⟨M,hM,hm⟩ := h.decay (n+(k*1+k)) τ hτ
  refine ⟨_,hM.trans_le (nextPrice_ge n k hM.le
    (show 0 ≤ B+4*(d+2:ℕ)*M by positivity) hσ),fun t ht => ?_⟩
  exact (hm t ht).raise (hg t ht) hb.exponent.1 h.exponent.2.le hB.le
    (by omega) hσ (by unfold σ; ring) hn

end Appendix.ClassicalUpgrade.HigherOrder
end FengWangKac.Boltzmann
