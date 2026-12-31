import FengWangKac.BoltzmannHSEbrDual

/-! # Two independent slab budgets for simultaneous translation of distant velocities -/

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


namespace Bootstrap

variable {j j₀ : Direction → ℝ}

open scoped Classical
theorem Switch.dual (hs : Switch K A L r ‖x-w‖ d₀)
    (hb : Charges b ν₀ G) (hp : Probe r ψ) (hv : 1 ≤ ‖v-x‖) (hγ : γ ∈ Icc (-3:ℝ) (-2)) :
    |pulse b L A r ‖x-w‖ γ ψ x v w| ≤ slabCost G 1 * r^2 * reverseWeight x v w r ∧
    |pulse b L A r ‖x-w‖ γ ψ x v w| ≤ slabCost G 1 * r^2 * directWeight x v w r := by
  have hc := slab_cost_nn hb.size le_rfl
  have hn := mul_nonneg hc (sq_nonneg r)
  have hu := mul_nonneg hn (reverseWeight_nn x v w r)
  have ht := mul_nonneg hn (directWeight_nn x v w r)
  rcases lt_or_ge ‖x-w‖ (1/16) with hd|hd
  · rw [hs.far_zero hb.folded hp hv hd γ,abs_zero]
    exact ⟨hu,ht⟩
  have hh := hs.far_spread hb hp hv (show γ ∈ Icc (-3:ℝ) 0 from
    ⟨hγ.1,by linarith [hγ.2]⟩)
  by_cases hy : v ∈ sheet x w r
  · rw [indicator_of_mem hy] at hh
    have hi := hh.trans (spread_inv hd hs.positive hb.size hγ)
    have h₀ : ‖x-w‖⁻¹ ≤ 16 := by
      rw [← one_div,div_le_iff₀ hs.pos]
      linarith
    refine ⟨hi.trans (mul_le_mul_of_nonneg_left ?_ hn),?_⟩
    · rcases le_or_gt (√r * ‖x-w‖) 1 with hl|hl
      · rw [reverseWeight,indicator_of_mem (show w ∈ outside x v r from
          reverse_sheet hp.radius hv hy hl)]
        exact h₀.trans (le_add_of_nonneg_left (Real.sqrt_nonneg r))
      have he : ‖x-w‖⁻¹ ≤ √r := by rw [← one_div,div_le_iff₀ hs.pos]; exact hl.le
      exact he.trans (le_add_of_nonneg_right (indicator_nonneg (fun _ _ => by norm_num) _))
    rw [directWeight,indicator_of_mem hy]
    exact hi.trans (mul_le_mul_of_nonneg_left h₀ hn)
  rw [indicator_of_notMem hy] at hh
  exact ⟨hh.trans hu,hh.trans ht⟩

def increment (f : Velocity → ℝ) (h v : Velocity) := |f v - f (v+h)|

theorem increment_nn (f : Velocity → ℝ) (h v : Velocity) : 0 ≤ increment f h v :=
  abs_nonneg _

theorem increment_meas (hf : Density f) (h : Velocity) : Measurable (increment f h) :=
  (hf.measurable.sub (hf.measurable.comp (measurable_id.add_const h))).abs

def together (f : Velocity → ℝ) (h v w : Velocity) :=
  increment f h v * f w + f (v+h) * increment f h w

theorem together_nn (hf : Density f) (h v w : Velocity) :
    0 ≤ together f h v w :=
  add_nonneg (mul_nonneg (increment_nn _ _ _) (hf.nonneg _))
    (mul_nonneg (hf.nonneg _) (increment_nn _ _ _))

theorem together_bound (hf : Density f) (h v w : Velocity) :
    |f v*f w - f (v+h)*f (w+h)| ≤ together f h v w := by
  refine (abs_sub_le _ (f (v+h)*f w) _).trans ?_
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_nonneg (hf.nonneg _),
    abs_of_nonneg (hf.nonneg _)]
  exact le_rfl

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
