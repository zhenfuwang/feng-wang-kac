import FengWangKac.BoltzmannOuterPower

/-! # Absorption of the gain on small deflections by any prescribed exponential weight -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums

def outerCost (γ L B δ : ℝ) :=
  (3*L+4*L^2) * exp (4*L^2/δ) * ((radialPower γ+1)/(δ/4))^(radialPower γ+1) * B

theorem outerCost_nonneg (hγ : VerySoft γ) (hl : 0 ≤ L) (hB : 0 ≤ B) (hd : 0 < δ) :
    0 ≤ outerCost γ L B δ := by
  have hp := radialPower_pos hγ
  unfold outerCost
  positivity

theorem exp_sqrt_weight (hx : 0 ≤ x₁) (hd : 0 < δ) (L : ℝ) :
    exp (2*L*√x₁) ≤ exp (4*L^2/δ) * exp (δ/4*x₁) := by
  rw [← Real.exp_add,Real.exp_le_exp,← sub_le_iff_le_add,le_div_iff₀ hd]
  have he := sq_nonneg (2*L-δ/2*√x₁)
  nlinarith only [he,congrArg (fun x => δ^2*x) (Real.sq_sqrt hx)]

theorem gain_absorption (hl : 0 ≤ L) (hs : 0 < s) (hd : 0 < δ)
    (hx : 0 < x₁) (hm : x₁ ≤ 2*m) :
    gainGrowth L (2*L*√x₁) * x₁^s ≤
      (3*L+4*L^2) * exp (4*L^2/δ) * (s/(δ/4))^s * exp (δ*m) := by
  have he : gainGrowth L (2*L*√x₁) ≤ (3*L+4*L^2) * exp (2*L*√x₁) := by
    rw [gainGrowth,add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (by positivity))) le_rfl
  refine (mul_le_mul (he.trans (mul_le_mul_of_nonneg_left (exp_sqrt_weight hx.le hd L)
    (by positivity))) (polynomial_absorption hs (by positivity : 0 < δ/4) hx)
      (by positivity) (by positivity)).trans ?_
  have ht : exp (δ/4*x₁) * exp (δ/4*x₁) ≤ exp (δ*m) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hm hd.le]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left ht (by positivity))

theorem LogSlice.outer_gain (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (h : SoftPart b γ W K) (hs : SmallChanges W) (hd : 0 < δ)
    (hp : ¬ DiagonalZone γ p) (hm : pairSize p ≤ 2*m) :
    |excess W f p| ≤ outerCost γ L b.betaTwo δ * exp (δ*m) := by
  have hl := hf.logControl.nonneg
  have hx := pairSize_pos p
  have hb := b.second_pos
  have hg := gainGrowth_nonneg hl (2*L*√(pairSize p))
  have hu (σ) (hσ : W (p,σ) ≠ 0) :
      2*L*√(pairSize p)*‖shift p σ‖ ≤ 2*L*√(pairSize p) :=
    mul_le_of_le_one_right (by positivity) ((shift_le_deflection p σ).trans (hs _ hσ))
  rw [← angularExcess_eq hf.density hf.continuous h.axial (h.bounded.integrable p)]
  refine (hf.gain_bound h.folded h.dominated p hu).trans ?_
  have he := (angularEnergy_le h.folded h.dominated p).trans
    (mul_le_mul_of_nonneg_right (radialFactor_outer hγ hp) hb.le)
  refine (mul_le_mul_of_nonneg_left he (mul_nonneg hg hx.le)).trans ?_
  have ha := gain_absorption hl (add_pos (radialPower_pos hγ) one_pos) hd hx hm
  rw [Real.rpow_add_one hx.ne'] at ha
  unfold outerCost
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right ha hb.le).trans_eq (by ring))

end FengWangKac.Boltzmann
