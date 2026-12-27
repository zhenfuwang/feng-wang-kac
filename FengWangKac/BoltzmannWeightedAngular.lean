import FengWangKac.BoltzmannWeightedIncrement

/-! # Gaussian domination of the reflected collision increment in density variables -/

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

def collisionScale (L C a : ℝ) := (3*L+8*L^2)*C^2*(1+2/a)

theorem collisionScale_nonneg (hl : 0 ≤ L) (ha : 0 < a) (C : ℝ) :
    0 ≤ collisionScale L C a := by unfold collisionScale; positivity

theorem pairBell_size (ha : 0 < a) (p : Pair) :
    pairBell a p * pairSize p ≤ (1+2/a) * pairBell (a/2) p := by
  have hp := energy_nonneg p
  have he : pairBell a p = exp (-(a/2)*energy p)*pairBell (a/2) p := by
    unfold pairBell
    rw [← exp_add]
    congr 1
    ring
  rw [he,mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  rw [neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _) (by positivity))
  rw [add_mul,mul_add (a/2*energy p),show a/2*energy p*(2/a) = energy p by field_simp]
  unfold pairSize
  linarith only [show 0 ≤ a/2*energy p by positivity,show 0 ≤ 2/a by positivity]

theorem pairBell_right (ha : 0 < a) (p : Pair) :
    pairBell a p ≤ exp (-a*‖p.2‖^2) :=
  exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_add_of_nonneg_left (sq_nonneg _)) (by linarith))

def densityIncrement (f : Velocity → ℝ) (p : Pair) (σ : Direction) :=
  product f f p * reflectedGain f p σ

def densityExcess (W : Rate) (f : Velocity → ℝ) (p : Pair) :=
  angularExcess W f p * product f f p

theorem densityExcess_eq (W : Rate) (f : Velocity → ℝ) (p : Pair) :
    densityExcess W f p = 1/2 * ∫ σ, W (p,σ)*densityIncrement f p σ ∂surface := by
  rw [densityExcess,angularExcess,mul_assoc,← integral_mul_const]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun σ => by unfold densityIncrement; ring)

theorem LogSlice.density_increment (h : LogSlice f c C a A L) (p : Pair) (σ : Direction) :
    |densityIncrement f p σ| ≤
      collisionScale L C a * pairBell (a/2) p * speed p^2 * (1-dot (incoming p) σ) := by
  have hl := h.logControl.nonneg
  have hd := sub_nonneg.mpr (dot_le (incoming p) σ)
  rw [densityIncrement,abs_mul,abs_of_pos (product_pos h.density _)]
  refine (h.weighted_mirror p σ).trans ?_
  unfold collisionScale
  exact le_trans (le_of_eq (by ring)) (le_trans
    (mul_le_mul_of_nonneg_left (pairBell_size h.bounds.decay p)
      (by positivity : 0 ≤ (3*L+8*L^2)*C^2*speed p^2*(1-dot (incoming p) σ)))
    (le_of_eq (by ring)))

theorem LogSlice.density_angular (h : LogSlice f c C a A L) (hb : b.Folded)
    (hw : ∀ z, W z ≤ full b γ z) (p : Pair) (σ : Direction) :
    ‖W (p,σ)*densityIncrement f p σ‖ ≤
      collisionScale L C a * pairBell (a/2) p * radialFactor γ (speed p) *
        secondWeight b (dot (incoming p) σ) := by
  have hc := collisionScale_nonneg h.logControl.nonneg h.bounds.decay C
  have hp : 0 ≤ pairBell (a/2) p := (exp_pos _).le
  refine (angular_density_bound hb hw (by positivity) (h.density_increment p σ)).trans_eq ?_
  unfold radialFactor
  ring

theorem LogSlice.density_integrable (h : LogSlice f c C a A L) (hb : b.Folded)
    (hw : ∀ z, W z ≤ full b γ z) (p : Pair) :
    Integrable (fun σ => W (p,σ)*densityIncrement f p σ) surface := by
  convert (h.gain_integrable hb hw p).const_mul (product f f p) using 1
  funext σ
  unfold densityIncrement
  ring

end FengWangKac.Boltzmann
