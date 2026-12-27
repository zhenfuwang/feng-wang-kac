import FengWangKac.BoltzmannSoftTaylor

/-! # Quadratic radial cancellation before and after reflection about the incoming axis -/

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

theorem shift_le_speed (p : Pair) (σ : Direction) : ‖shift p σ‖ ≤ speed p := by
  apply le_of_sq_le_sq _ (speed_nonneg _)
  rw [shift_square]
  have hl := (abs_le.mp (abs_dot (incoming p) σ)).1
  linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg (speed p))]

theorem TestBound.product_flux (h : TestBound H L) (p : Pair) (σ : Direction) :
    |productFlux H p σ| ≤ 5*L^2*speed p*‖shift p σ‖ := by
  have hl := ((productLinear H p).le_opNorm (shift p σ)).trans
    (mul_le_mul_of_nonneg_right (h.product_linear p) (norm_nonneg _))
  rw [Real.norm_eq_abs] at hl
  have he := h.product_remainder p σ
  have hu := mul_le_mul_of_nonneg_left (shift_le_speed p σ)
    (by positivity : 0 ≤ L^2*‖shift p σ‖)
  apply abs_le.mpr
  constructor <;> linarith only [hu,(abs_le.mp he).1,(abs_le.mp he).2,
    (abs_le.mp hl).1,(abs_le.mp hl).2]

theorem TestBound.product_shift (h : TestBound H L) (p : Pair) (σ : Direction) :
    |productFlux H p σ| ≤ 2*L^2*‖shift p σ‖ := by
  let z := shift p σ
  have hi := h.increment (p.1+z) p.1
  have hj := h.increment (p.2-z) p.2
  rw [add_sub_cancel_left] at hi
  rw [sub_right_comm,sub_self,zero_sub,norm_neg] at hj
  have he : productFlux H p σ = (H (p.1+z)-H p.1)*H (p.2-z)+
      H p.1*(H (p.2-z)-H p.2) := by
    rw [productFlux,outgoing_shift,product,product]
    dsimp only [z]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hu (v : Velocity) : |H v| ≤ L := (Real.norm_eq_abs _).symm.trans_le (h.value v)
  refine (add_le_add (mul_le_mul hi (hu _) (abs_nonneg _)
    (mul_nonneg h.nonneg (norm_nonneg _)))
    (mul_le_mul (hu _) hj (abs_nonneg _) h.nonneg)).trans_eq ?_
  unfold z
  ring

theorem TestBound.product_mirror (h : TestBound H L) (p : Pair) (σ : Direction) :
    |mirrorSum (product H H) p σ| ≤ 5*L^2*speed p^2*(1-dot (incoming p) σ) := by
  let ω := mirror (incoming p) σ
  have h₁ := h.product_remainder p σ
  have h₂ := h.product_remainder p ω
  have hl := ((productLinear H p).le_opNorm (shift p σ+shift p ω)).trans
    (mul_le_mul_of_nonneg_right (h.product_linear p) (norm_nonneg _))
  unfold ω at hl h₂
  rw [map_add,Real.norm_eq_abs,shift_sum_norm] at hl
  rw [shift_square] at h₁ h₂
  rw [dot_mirror] at h₂
  change |productFlux H p σ + productFlux H p (mirror (incoming p) σ)| ≤ _
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,
    (abs_le.mp h₂).2,(abs_le.mp hl).1,(abs_le.mp hl).2]

end FengWangKac.Boltzmann
