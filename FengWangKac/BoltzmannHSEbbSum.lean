import FengWangKac.BoltzmannHSEbaCompare

/-! # Summing scale oscillations toward a pointwise value -/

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

def sumCost (C δ : ℝ) := 4*C / (1-(1/2:ℝ)^δ)

theorem ratio_lt (hδ : 0 < δ) : (1/2:ℝ)^δ < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) hδ

theorem sumCost_nn (hc : 0 ≤ C) (hδ : 0 < δ) : 0 ≤ sumCost C δ :=
  div_nonneg (by positivity) (sub_nonneg.mpr (ratio_lt hδ).le)

theorem sum_split (hr : 0 < r) (hδ : 0 < δ) (C : ℝ) :
    4*C*r^δ + sumCost C δ * (r/2)^δ = sumCost C δ * r^δ := by
  have hh := sub_pos.mpr (ratio_lt hδ)
  rw [show r/2 = (1/2)*r by ring,Real.mul_rpow (by norm_num) hr.le,sumCost]
  field_simp
  ring

theorem Flat.dyadic (ho : Flat f (X+2) C R δ) (hf : Density f)
    (hc : 0 ≤ C) (hδ : 0 < δ) (hr : r ∈ Ioc 0 R) (hu : r ≤ 1)
    (hs : 0 < s) (hs' : s ≤ r) (hx : ‖x‖ ≤ X) (n : ℕ) (hn : r ≤ 2^n*s) :
    |mean r f x - mean s f x| ≤ sumCost C δ * r^δ := by
  induction n generalizing r with
  | zero =>
    have hp := hr.1
    rw [pow_zero,one_mul] at hn
    rw [le_antisymm hs' hn,sub_self,abs_zero]
    exact mul_nonneg (sumCost_nn hc hδ) (by positivity)
  | succ n ih =>
    have hp := hr.1
    rw [← sum_split hp hδ]
    rcases le_total r (2*s) with he|he
    · exact (ho.compare hf hc hδ.le hr hu hs hs' he hx).trans
        (le_add_of_nonneg_right (mul_nonneg (sumCost_nn hc hδ) (by positivity)))
    rw [pow_succ] at hn
    have hr' : r/2 ∈ Ioc 0 R := ⟨by positivity,by linarith [hr.2]⟩
    refine (abs_sub_le _ (mean (r/2) f x) _).trans (add_le_add ?_ ?_)
    · exact ho.compare hf hc hδ.le hr hu hr'.1 (by linarith) (by linarith) hx
    exact ih hr' (by linarith) (by linarith) (by linarith)

theorem Flat.all_scales (ho : Flat f (X+2) C R δ) (hf : Density f)
    (hc : 0 ≤ C) (hδ : 0 < δ) (hr : r ∈ Ioc 0 R) (hu : r ≤ 1)
    (hs : 0 < s) (hs' : s ≤ r) (hx : ‖x‖ ≤ X) :
    |mean r f x - mean s f x| ≤ sumCost C δ * r^δ := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (r/s) (by norm_num : 1 < (2:ℝ))
  exact ho.dyadic hf hc hδ hr hu hs hs' hx n ((div_lt_iff₀ hs).mp hn).le

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
