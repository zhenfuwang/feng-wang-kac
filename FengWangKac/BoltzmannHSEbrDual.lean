import FengWangKac.BoltzmannHSEbrSpill

/-! # Reciprocal slab control in the two integration orders -/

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
theorem spread_inv (hd : 1/16 ≤ d) (hr : 0 < r) (hG : 1 ≤ G)
    (hγ : γ ∈ Icc (-3:ℝ) (-2)) :
    spread G γ r d ≤ slabCost G 1 * r^2 * d⁻¹ := by
  have hd' : 0 < d := by linarith
  have hh : d^(γ+2) ≤ 16 := by
    have hi := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 1/16) hd
      (by linarith [hγ.2] : γ+2 ≤ 0)
    refine hi.trans ((Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 1/16)
      (by norm_num) (show -1 ≤ γ+2 by linarith [hγ.1])).trans_eq ?_)
    norm_num [Real.rpow_neg_one]
  have he : d^(γ+1) ≤ 16*d⁻¹ := by
    rw [show γ+1 = γ+2+(-1) by ring,Real.rpow_add hd',Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  have hp := slab_cost_nn hG le_rfl
  apply le_of_mul_le_mul_right _ (show 0 < 1*(16*r) by positivity)
  rw [spread_eq hd']
  exact (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ slabCost G 1 * r^3)).trans_eq (by ring)

theorem reverse_sheet (hr : 0 < r) (hv : 1 ≤ ‖v-x‖) (hs : v ∈ sheet x w r)
    (hd : √r * ‖x-w‖ ≤ 1) : w ∈ slab x (incoming (v,x)) (16*√r) := by
  have ht : ‖v-x‖ *
      |⟪(incoming (v,x):Velocity),w-x⟫_ℝ| =
      ‖x-w‖ * |⟪(incoming (x,w):Velocity),v-x⟫_ℝ| := by
    rw [← abs_of_nonneg (norm_nonneg (v-x)),← abs_mul,← real_inner_smul_left,
      ← abs_of_nonneg (norm_nonneg (x-w)),← abs_mul,← real_inner_smul_left]
    rw [show ‖v-x‖ • (incoming (v,x):Velocity) = v-x from Boltzmann.relative_eq (v,x),
      show ‖x-w‖ • (incoming (x,w):Velocity) = x-w from Boltzmann.relative_eq (x,w),
      real_inner_comm,← neg_sub x w,inner_neg_left,abs_neg]
  refine (le_mul_of_one_le_left (abs_nonneg _) hv).trans ?_
  rw [ht]
  refine (mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans ?_
  have hh := mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg r)
  rw [← mul_assoc,Real.mul_self_sqrt hr.le] at hh
  linarith

def outside (x v : Velocity) (r : ℝ) :=
  slab x (incoming (v,x)) (16*√r)

def reverseWeight (x v w : Velocity) (r : ℝ) :=
  √r + (outside x v r).indicator (fun _ => (16:ℝ)) w

def directWeight (x v w : Velocity) (r : ℝ) :=
  (sheet x w r).indicator (fun _ => (16:ℝ)) v

theorem reverseWeight_nn (x v w : Velocity) (r : ℝ) :
    0 ≤ reverseWeight x v w r :=
  add_nonneg (Real.sqrt_nonneg _) (indicator_nonneg (fun _ _ => by norm_num) _)

theorem directWeight_nn (x v w : Velocity) (r : ℝ) :
    0 ≤ directWeight x v w r := indicator_nonneg (fun _ _ => by norm_num) _

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
