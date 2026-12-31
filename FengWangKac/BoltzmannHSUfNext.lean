import FengWangKac.BoltzmannHSUfComponent

/-! # Gaining one full derivative and a positive Hölder exponent -/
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

def nextPrice (n k : ℕ) (M B σ : ℝ) :=
  charge (k*1+k) (derivativePrice (n+(k*1+k)) M B σ) (B+2*series B σ)

theorem nextPrice_ge (n k : ℕ) (hm : 0 ≤ M) (hB : 0 ≤ B) (hσ : 0 < σ) :
    M ≤ nextPrice n k M B σ := by
  have hs := series_nonneg hB hσ
  have hi : M ≤ derivativePrice (n+(k*1+k)) M B σ := charge_ge _ hm hs
  exact hi.trans (charge_ge _ (hm.trans hi) (by positivity))

theorem Gain.along (hg : Gain 2 (1+σ) B f)
    (hs : Size (n+(k*1+k)) M f) (hf : ContDiff ℝ 1 f)
    (hB : 0 ≤ B) (hσ : 0 < σ) (hk : ((k*1+k:ℕ):ℝ) ≤ n*σ) (hξ : ‖ξ‖ ≤ 1) :
    Holder k (σ/2) (nextPrice n k M B σ) 0 (HigherOrder.along ξ f) := by
  have hM := (abs_nonneg _).trans (hs.bound 0)
  have hi := hg.derivative_size hs hf hB hσ hξ hk
  have hu := hg.shift hf hσ hξ
  have hp := series_nonneg hB hσ
  have hj : 0 ≤ B+2*series B σ := by positivity
  have hh := charge_ge (k*1+k) (hM.trans
    (show M ≤ derivativePrice (n+(k*1+k)) M B σ from charge_ge _ hM hp)) hj
  have he := (hf.continuous_fderiv le_rfl).clm_apply (continuous_const (y := ξ))
  exact ⟨hi.mono (by omega) hh,he,hi.interpolate hu hj (by norm_num; linarith)⟩

theorem Holder.next_order (hf : Holder (n+(k*1+k)) α M d f) (hd : 0 < d)
    (hB : 0 ≤ B) (hσ : 0 < σ) (hk : ((k*1+k:ℕ):ℝ) ≤ n*σ)
    (hg : ∀ ⦃ys⦄, Fits ys 1 → ys.length = d → Gain 2 (1+σ) B (directions ys f)) :
    Holder k (σ/2) (nextPrice n k M B σ) (d+1) f := by
  have hM := nextPrice_ge n k hf.nonneg hB hσ
  rw [Nat.add_comm d 1]
  refine hf.rebuild (by omega) hM ?_
  intro xs hw hn
  have hc := hf.component hd hσ hg hw hn
  have hs := (hf.top hw hn).size
  exact ⟨hs.mono (by omega) hM,hc,fun ⦃ξ⦄ hξ =>
    (hg hw hn).along hs hc hB hσ hk hξ⟩

theorem Holder.raise (hf : Holder (n+(k*1+k)) α M d f)
    (hg : Gain (d+2) (order d α + gain ν₀) B f)
    (hν : 0 < ν₀) (ha : α ≤ 1) (hB : 0 ≤ B) (hd : 0 < d)
    (hσ : 0 < σ) (he : improved d ν₀ α = 1+σ)
    (hk : ((k*1+k:ℕ):ℝ) ≤ n*σ) :
    Holder k (σ/2) (nextPrice n k M (B+4*d*M) σ) (d+1) f := by
  have hM := hf.nonneg
  refine hf.next_order hd (by positivity) hσ hk ?_
  intro xs hw hn
  rw [← he]
  exact hf.transfer hg hν ha hB hw hn

theorem next_index (hσ : 0 < σ) (k : ℕ) :
    ∃ n : ℕ, ((k*1+k:ℕ):ℝ) ≤ n*σ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (((k*1+k:ℕ):ℝ)/σ)
  exact ⟨n,((div_lt_iff₀ hσ).mp hn).le⟩

end Appendix.ClassicalUpgrade.HigherOrder
end FengWangKac.Boltzmann
