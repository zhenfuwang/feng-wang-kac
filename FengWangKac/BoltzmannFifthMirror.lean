import FengWangKac.BoltzmannFifthTangent

/-! # The reflected fifth moment increment for separated and comparable energies -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Late
open JointEntropyPair Sharp Sums InformationTheory LongTime Relaxation Appendix

variable {n k m : ℕ} {i j : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {p : Pair} {σ : Direction} {V : Configuration n} {F G : Configuration n → ℝ}
variable {x y z h X Y S I : ℝ} {Z : ∀ n, ℝ → State n}
variable {μ : Measure Velocity} {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ}
variable {ξ η : Velocity} {ρ κ : ℝ} {ι : Type*}

def fifth (v : Velocity) := bracket v ^ 5

def sumRoot (p : Pair) := bracket p.1 + bracket p.2

def rate (p : Pair) := slope (Relaxation.total p) (sumRoot p)

theorem sumRoot_pos (p : Pair) : 0 < sumRoot p := add_pos (bracket_pos _) (bracket_pos _)

theorem total_le (p : Pair) : Relaxation.total p ≤ sumRoot p ^ 2 := by
  unfold Relaxation.total sumRoot
  linarith only [mul_pos (bracket_pos p.1) (bracket_pos p.2)]

theorem rate_bounds (h : Relaxation.Order p X Y) : rate p ∈ Set.Icc (X/4) (2*X) := by
  have he : sumRoot p = X+Y := by
    rcases h.coords with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact add_comm _ _
  rw [rate,h.total,he]
  exact slope_bounds h.large h.small.le h.le

theorem roots (p : Pair) :
    pairSum fifth p = fifthValue (Relaxation.total p) (sumRoot p) :=
  fifth_eq _ _

theorem imbalance_square (p : Pair) :
    imbalance p ^ 2 = contrast (Relaxation.total p) (sumRoot p) := by
  rw [Relaxation.difference]
  exact contrast_eq _ _

theorem fifth_change (p : Pair) (σ : Direction) :
    pairSum fifth (outgoing p σ) - pairSum fifth p ≤
      rate p * (imbalance (outgoing p σ)^2 - imbalance p ^ 2) := by
  have he : Relaxation.total (outgoing p σ) = Relaxation.total p :=
    by rw [total_eq,total_eq,energy_outgoing]
  rw [roots,roots,imbalance_square,imbalance_square,he]
  exact tangent (sumRoot_pos p) (sumRoot_pos _).le (total_le p)
    (he.ge.trans (total_le _))

theorem fifth_mirror (p : Pair) (σ : Direction) :
    mirrorSum (pairSum fifth) p σ ≤
      2 * rate p * (Relaxation.kick p σ ^ 2 - imbalance p ^ 2 * width p σ) := by
  unfold mirrorSum
  refine (add_le_add (fifth_change _ _) (fifth_change _ _)).trans_eq ?_
  rw [← mul_add,reflected_square]
  ring

theorem fifth_bound (h : Relaxation.Order p X Y) (σ : Direction) :
    mirrorSum (pairSum fifth) p σ ≤
      2 * rate p * ((4*speed p^2*Y^2 - imbalance p^2) * width p σ) := by
  have hp := (show 0 < X/4 from div_pos h.large (by norm_num)).le.trans (rate_bounds h).1
  apply (fifth_mirror p σ).trans
  rw [sub_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (h.transverse σ) le_rfl) (by positivity)

theorem fifth_upper (h : Relaxation.Order p X Y) (σ : Direction) :
    mirrorSum (pairSum fifth) p σ ≤ 16 * X * Y^2 * speed p^2 * width p σ := by
  have hx := h.large
  have hw := width_nonneg p σ
  refine (fifth_bound h σ).trans ?_
  have hp := (show 0 < X/4 by positivity).le.trans (rate_bounds h).1
  have hy := mul_le_mul_of_nonneg_right (sub_le_self (4*speed p^2*Y^2) (sq_nonneg (imbalance p))) hw
  refine (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 2 * rate p)).trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rate_bounds h).2 zero_le_two)
    (by positivity : 0 ≤ 4*speed p^2*Y^2*width p σ)).trans_eq (by ring)

theorem fifth_negative (h : Relaxation.Order p X Y) (hx : 8*Y ≤ X) (σ : Direction) :
    mirrorSum (pairSum fifth) p σ ≤ -(X^5/4) * width p σ := by
  have hy := h.large
  have hw := width_nonneg p σ
  have hp := (show 0 < X/4 by positivity).le.trans (rate_bounds h).1
  refine (fifth_bound h σ).trans ?_
  have ht := mul_le_mul_of_nonneg_right (h.gap hx) hw
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*rate p)).trans ?_
  exact (mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left (rate_bounds h).1 zero_le_two)
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hw)).trans_eq (by ring)

end Late
end FengWangKac.Boltzmann
