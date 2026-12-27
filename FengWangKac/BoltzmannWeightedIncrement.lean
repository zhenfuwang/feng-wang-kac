import FengWangKac.BoltzmannLargeGain

/-! # An exponential remainder controlled by both endpoint densities -/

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
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}

theorem exp_endpoint (x : ℝ) : exp x - 1 - x ≤ x^2 * (1 + exp x) := by
  have hu : exp x - 1 ≤ x * exp x := by
    have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hh
    linarith only [hh]
  refine le_trans (b := x*(exp x-1)) (by linarith only [hu]) ?_
  rcases le_total x 0 with hx | hx
  · have ht : x ≤ exp x - 1 := by linarith only [add_one_le_exp x]
    linarith only [mul_le_mul_of_nonpos_left ht hx,mul_nonneg (sq_nonneg x) (exp_pos x).le]
  linarith only [mul_le_mul_of_nonneg_left hu hx,sq_nonneg x]

theorem ratio_endpoint (hf : PositiveDensity f) (p : Pair) (σ : Direction) :
    product f f p * (gainRatio f (p,σ) - 1 - logIncrement f p σ) ≤
      logIncrement f p σ ^ 2 * (product f f p + outgoingMass f (p,σ)) := by
  have hh := exp_endpoint (logIncrement f p σ)
  rw [show exp (logIncrement f p σ) = gainRatio f (p,σ) from
    Real.exp_log (gainRatio_pos hf _)] at hh
  refine (mul_le_mul_of_nonneg_left hh (product_pos hf p).le).trans_eq ?_
  rw [mul_left_comm,mul_add,mul_one]
  have he : product f f p * gainRatio f (p,σ) = outgoingMass f (p,σ) :=
    mul_div_cancel₀ _ (product_pos hf p).ne'
  rw [he]

theorem LogSlice.ratio_endpoint_bound (h : LogSlice f c C a A L) (p : Pair) (σ : Direction) :
    product f f p * (gainRatio f (p,σ) - 1 - logIncrement f p σ) ≤
      4*L^2 * (C^2*pairBell a p) * pairSize p * speed p^2 * (1-dot (incoming p) σ) := by
  have he : 0 ≤ outgoingMass f (p,σ) := (product_pos h.density _).le
  have hd := sub_nonneg.mpr (dot_le (incoming p) σ)
  have hp := pairSize_pos p
  have hj : outgoingMass f (p,σ) ≤ C^2*pairBell a p := h.bounds.outgoing_upper (p,σ)
  refine (ratio_endpoint h.density p σ).trans ((mul_le_mul (h.square_energy p σ)
    (add_le_add (h.bounds.pair_upper p) hj) (add_nonneg (product_pos h.density _).le he)
    (by positivity)).trans_eq ?_)
  ring

theorem LogSlice.weighted_mirror (h : LogSlice f c C a A L) (p : Pair) (σ : Direction) :
    product f f p * |reflectedGain f p σ| ≤
      (3*L+8*L^2) * (C^2*pairBell a p) * pairSize p * speed p^2 * (1-dot (incoming p) σ) := by
  have ht := h.logControl.nonneg
  have hp := pairSize_pos p
  have hd := sub_nonneg.mpr (dot_le (incoming p) σ)
  have hf := product_pos h.density p
  have hb : 0 ≤ pairBell a p := (exp_pos _).le
  have hl := mul_le_mul_of_nonneg_left (abs_le.mp (h.log_mirror p σ)).2 hf.le
  have he := h.ratio_endpoint_bound p σ
  have he' := h.ratio_endpoint_bound p (mirror (incoming p) σ)
  rw [dot_mirror] at he'
  have hx := mul_le_mul_of_nonneg_right (h.bounds.pair_upper p)
    (show 0 ≤ 3*L*pairSize p*speed p^2*(1-dot (incoming p) σ) by positivity)
  have hn : 0 ≤ 8*L^2*(C^2*pairBell a p)*pairSize p*speed p^2*(1-dot (incoming p) σ) :=
    by positivity
  rw [← abs_of_pos hf,← abs_mul,abs_le]
  refine ⟨?_,?_⟩
  · linarith only [hx,hn,mul_le_mul_of_nonneg_left (h.gain_lower p σ) hf.le]
  unfold reflectedGain
  unfold reflectedLog at hl
  linarith only [hx,hl,he,he']

end FengWangKac.Boltzmann
