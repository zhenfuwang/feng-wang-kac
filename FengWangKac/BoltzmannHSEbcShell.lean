import FengWangKac.BoltzmannHSEbcCut

/-! # Geometric comparison along truncated shells -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior

theorem cut_shell (hf : Density f) (hμ : 0 < μ) (hr : 0 < r)
    (hR : 0 < R) (x : Velocity) :
    (∫ v in closedBall x R, cut f x μ r v) ≤
      (R/2)^(-μ)*(∫ v in closedBall x R, f v) +
      ∫ v in closedBall x (R/2), cut f x μ r v := by
  have hi := cut_int hf hμ hr x
  have hj := hf.integrable.indicator (measurableSet_closedBall (x := x) (ε := R))
  simp only [← integral_indicator measurableSet_closedBall,← integral_const_mul]
  rw [← integral_add (hj.const_mul _) (hi.indicator measurableSet_closedBall)]
  refine integral_mono (hi.indicator measurableSet_closedBall)
    ((hj.const_mul _).add (hi.indicator measurableSet_closedBall)) fun v => ?_
  have hs : 0 ≤ (closedBall x (R/2)).indicator (cut f x μ r) v :=
    indicator_nonneg (fun v _ => cut_nn hf x μ r v) v
  by_cases hv : v ∈ closedBall x R
  · rw [indicator_of_mem hv,indicator_of_mem hv]
    by_cases hv' : v ∈ closedBall x (R/2)
    · rw [indicator_of_mem hv']
      exact le_add_of_nonneg_left (mul_nonneg (by positivity) (hf.nonneg _))
    rw [mem_closedBall,dist_eq_norm] at hv'
    exact (cut_inside hf hμ (half_pos hR)
      ((le_of_not_ge hv').trans (le_max_right _ _))).trans (le_add_of_nonneg_right hs)
  rw [indicator_of_notMem hv,indicator_of_notMem hv,mul_zero,zero_add]
  exact hs

theorem BallGrowth.iterate (hg : BallGrowth f x r C α) (hf : Density f)
    (hc : 0 ≤ C) (hμ : 0 < μ) (ha : μ < α) (hr : 0 < r)
    (hR : r ≤ R) (n : ℕ) (hn : R ≤ 2^n*r) :
    (∫ v in closedBall x R, cut f x μ r v) ≤ invCost C α μ * R^(α-μ) := by
  induction n generalizing R with
  | zero =>
    have hp := hr.trans_le hR
    rw [pow_zero,one_mul] at hn
    rw [← invCost_step ha hp]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left
      (hg R hp hR) (by positivity)) (mul_nonneg (invCost_nn hc ha) (by positivity)))
    rw [add_zero,← integral_const_mul]
    exact integral_mono (cut_int hf hμ hr x).integrableOn
      (hf.integrable.integrableOn.const_mul _) fun v =>
        cut_inside hf hμ (half_pos hp) (le_max_of_le_left (by linarith))
  | succ n ih =>
    have hp := hr.trans_le hR
    rw [← invCost_step ha hp]
    have hh := mul_le_mul_of_nonneg_left (hg R hp hR) (show 0 ≤ (R/2)^(-μ) by positivity)
    rcases le_total (R/2) r with hs|hs
    · refine le_trans ?_ (add_le_add hh (mul_nonneg (invCost_nn hc ha) (by positivity)))
      rw [add_zero,← integral_const_mul]
      exact integral_mono (cut_int hf hμ hr x).integrableOn
        (hf.integrable.integrableOn.const_mul _) fun v =>
          cut_inside hf hμ (half_pos hp) (le_max_of_le_left hs)
    rw [pow_succ] at hn
    exact (cut_shell hf hμ hr hp x).trans (add_le_add hh (ih hs (by linarith)))

theorem BallGrowth.truncated (hg : BallGrowth f x r C α) (hf : Density f)
    (hc : 0 ≤ C) (hμ : 0 < μ) (ha : μ < α) (hr : 0 < r) (hR : r ≤ R) :
    Expected (volume.restrict (closedBall x R)) (cut f x μ r)
      (invCost C α μ * R^(α-μ)) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (R/r) (by norm_num : 1 < (2:ℝ))
  exact ⟨(cut_int hf hμ hr x).integrableOn,
    hg.iterate hf hc hμ ha hr hR n ((div_lt_iff₀ hr).mp hn).le⟩

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
