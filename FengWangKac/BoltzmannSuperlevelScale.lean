import FengWangKac.BoltzmannSuperlevelBand

/-! # Choice of velocity and angular scales for the high-density iteration -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}

structure Schedule (b : Angular) (ν₀ l R K B d : ℝ) (k p : ℕ) (U L M : ℝ) : Prop where
  time : 0 < d
  radius : 0 < R
  coefficient : 0 ≤ K
  exponent : 4 ≤ (k:ℝ)*ν₀
  order : p = 3*k+1
  wide : 1 ≤ U
  far : 2 * (2:ℝ)^p * B ≤ U^p
  narrow : 2 ≤ L
  high : 512 * R * L^3 ≤ M
  dominates : 2 * retention R U * (16*b.betaTwo*K + 4/d) * (2*2^p) <
    bandCost l 1 ν₀ * L^ν₀

theorem choose_order (hν : 0 < ν₀) :
    ∃ k p : ℕ, 4 ≤ (k:ℝ)*ν₀ ∧ p = 3*k+1 := by
  obtain ⟨k,hk⟩ := exists_nat_ge (4/ν₀)
  exact ⟨k,3*k+1,(div_le_iff₀ hν).mp hk,rfl⟩

theorem choose_schedule (hν : 0 < ν₀) (hl : 0 < l) (hR : 0 < R) (hK : 0 ≤ K)
    (hd : 0 < d) (hk : 4 ≤ (k:ℝ)*ν₀) (hp : p = 3*k+1) (b : Angular) (B : ℝ) :
    ∃ U L M, Schedule b ν₀ l R K B d k p U L M := by
  let U := max 1 (2*(2:ℝ)^p*B)
  have hu : 1 ≤ U := le_max_left _ _
  have ht : 2*(2:ℝ)^p*B ≤ U^p :=
    (le_max_right _ _).trans (le_self_pow₀ hu (by omega))
  have hh := (tendsto_rpow_atTop hν).const_mul_atTop (bandCost_pos hl one_pos ν₀)
  obtain ⟨L,hL,he⟩ := ((eventually_ge_atTop (2:ℝ)).and
    (hh.eventually (eventually_gt_atTop
      (2*retention R U*(16*b.betaTwo*K+4/d)*(2*2^p))))).exists
  exact ⟨U,L,512*R*L^3,hd,hR,hK,hk,hp,hu,ht,hL,le_rfl,he⟩

namespace Schedule
variable (h : Schedule b ν₀ l R K B d k p U L M)
include h

theorem base_pos : 0 < M := by
  have := h.radius
  have : 0 < L := by linarith only [h.narrow]
  exact lt_of_lt_of_le (by positivity) h.high

theorem fits (hx : 1 ≤ X) :
    2 * (L*X^k)⁻¹ ≤ π/2 := by
  have hz : 2 ≤ L*X^k := h.narrow.trans (le_mul_of_one_le_right
    (by linarith only [h.narrow]) (one_le_pow₀ hx))
  rw [← div_eq_mul_inv]
  exact ((div_le_one (by linarith : 0 < L*X^k)).mpr hz).trans (by linarith [two_le_pi])

theorem far_error (hx : 1 ≤ X) :
    1/(2*(2*X)^p) + ((U*X)^p)⁻¹ * B ≤ 1/(2*X)^p := by
  have hx' := zero_lt_one.trans_le hx
  have hu := zero_lt_one.trans_le h.wide
  rw [mul_pow, mul_pow U]
  field_simp
  linarith only [h.far]

theorem small (hx : 1 ≤ X) (hy : M/(2*X)*Y ≤ 1/X^p) :
    256*R*Y ≤ ((L*X^k)⁻¹)^3 := by
  have hM := h.base_pos
  have hx' := zero_lt_one.trans_le hx
  have hL : 0 < L := by linarith only [h.narrow]
  have hR := h.radius
  rw [h.order,pow_succ,show 3*k = k*3 by omega,pow_mul] at hy
  have ht : Y ≤ 2/(M*(X^k)^3) := by
    field_simp at hy ⊢
    linarith only [hy]
  refine (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 256*R)).trans ?_
  rw [inv_pow,mul_pow]
  field_simp
  linarith only [h.high]
end Schedule

end Superlevel
end FengWangKac.Boltzmann.Continuation.Viscosity
