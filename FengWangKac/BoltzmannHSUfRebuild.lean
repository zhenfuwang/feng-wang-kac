import FengWangKac.BoltzmannHSUfFirst

/-! # Rebuilding weighted bounds from estimates on the top derivatives -/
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

theorem Holder.rebuild (hf : Holder j α M d f) (hj : k ≤ j) (hm : M ≤ B)
    (h : ∀ ⦃xs⦄, Fits xs 1 → xs.length = d → Holder k σ B n (directions xs f)) :
    Holder k σ B (n+d) f := by
  induction d generalizing f with
  | zero => exact h (fits_nil _) rfl
  | succ d ih =>
    exact ⟨hf.size.mono hj hm,hf.c1,fun ⦃ξ⦄ hξ => ih (hf.next hξ)
      (fun ⦃xs⦄ hxs hn => h (fits_cons.mpr ⟨hξ,hxs⟩) (by rw [List.length_cons,hn]))⟩

theorem Shift.mono (hf : Shift k α M f) (hm : M ≤ B) : Shift k α B f := by
  intro h x hh hx v
  have hp := hh.1
  exact (hf hh hx v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hm (by positivity)) (tail_pos _ _).le)

def charge (j : ℕ) (M B : ℝ) := B + (2^j+1)*M

theorem charge_ge (j : ℕ) (hm : 0 ≤ M) (hB : 0 ≤ B) : M ≤ charge j M B := by
  unfold charge
  linarith only [hB,show 0 ≤ (2:ℝ)^j*M by positivity]

theorem Holder.upgrade (hf : Holder (k*n+k) α M d f)
    (hβ : μ ≤ (σ-μ)*n) (hB : 0 ≤ B)
    (h : ∀ ⦃xs⦄, Fits xs 1 → xs.length = d → Shift 0 σ B (directions xs f)) :
    Holder k μ (charge (k*n+k) M B) d f := by
  have hM := charge_ge (k*n+k) hf.nonneg hB
  have hi : k ≤ k*n+k := by omega
  rw [← Nat.zero_add d]
  refine hf.rebuild hi hM ?_
  intro xs hx hn
  have hu := hf.top hx hn
  exact ⟨hu.size.mono hi hM,hu.cont,hu.size.interpolate (h hx hn) hB hβ⟩

theorem Holder.improve (hf : Holder (k*n+k) α M d f)
    (hg : Gain (d+2) (order d α + gain ν₀) B f)
    (hν : 0 < ν₀) (ha : α ≤ 1) (hB : 0 ≤ B)
    (hs : σ < 1) (he : σ ≤ improved d ν₀ α) (hn : μ ≤ (σ-μ)*n) :
    Holder k μ (charge (k*n+k) M (price M (B+4*d*M) σ)) d f := by
  have hM := hf.nonneg
  exact hf.upgrade hn (price_nonneg hM _ _) (fun ⦃xs⦄ hxs hlen =>
    (hf.transfer hg hν ha hB hxs hlen).first (hf.top hxs hlen).size (by positivity) hs he)

end Appendix.ClassicalUpgrade.HigherOrder
end FengWangKac.Boltzmann
