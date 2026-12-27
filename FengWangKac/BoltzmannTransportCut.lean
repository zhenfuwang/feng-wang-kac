import FengWangKac.BoltzmannNearCollision

/-! # Preservation of the velocity and angular cutoffs under outward perturbations -/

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
variable {rate source : ℝ → ℝ}

def largeCut (b : Angular) (γ ε : ℝ) := largePart (cutoff b γ ε) 1

theorem largeCut_le (b : Angular) (γ ε : ℝ) (z : Event) :
    largeCut b γ ε z ≤ largeRate b γ z := largePart_mono (cutoff_le _ _ _) _ z

theorem largeCut_bounded (hb : PowerAngles b β ν₀ θ l D) (hγ : VerySoft γ) (ε : ℝ) :
    (largeCut b γ ε).pair.Bounded (largeFrequency b γ 1) :=
  Rate.bounded_of_le (largeRate_bounded hb hγ) (largeCut_le _ _ _)

theorem largeCut_eq (b : Angular) (γ ε : ℝ) (p : Pair) (σ : Direction) :
    largeCut b γ ε (p,σ) = if 1 < deflection (p,σ) ∧ cosine p σ ≤ cos ε ∧
      (0 ≤ γ ∨ ε ≤ speed p) then full b γ (p,σ) else 0 := by
  by_cases h : 1 < deflection (p,σ)
  · rw [largeCut,largePart,(smallDeflection 1).compl.inside _ (show (p,σ) ∈
      (smallDeflection 1).compl.region from h.not_ge),cutoff_eq]
    simp only [h,true_and]
  rw [largeCut,largePart,(smallDeflection 1).compl.outside _ (show (p,σ) ∉
    (smallDeflection 1).compl.region from fun hh => h (not_le.mp hh)),if_neg (fun hh => h hh.1)]

theorem Rate.eq_of_values (he : ∀ z, W z = W' z) : W = W' := by
  cases W
  cases W'
  congr
  exact funext he

theorem largeCut_zero (b : Angular) (γ : ℝ) : largeCut b γ 0 = largeRate b γ := by
  have he : cutoff b γ 0 = full b γ := by
    apply Rate.eq_of_values
    intro z
    rw [cutoff_eq,cos_zero,if_pos ⟨(le_abs_self _).trans (abs_cosine _ _),
      Or.inr (speed_nonneg _)⟩]
  rw [largeCut,he]
  rfl

theorem speed_power_transport (hγ : γ ≤ 0) (hr : 1/π < r) (hs : r ≤ s)
    (hh : s ≤ r+1) : r^γ ≤ (1+π)^(-γ)*s^γ := by
  have hp := (one_div_pos.mpr pi_pos).trans hr
  have hv := hp.trans_le hs
  have ht : s ≤ (1+π)*r := by linarith only [hh,(div_lt_iff₀ pi_pos).mp hr]
  have he := Real.rpow_le_rpow_of_exponent_nonpos hv ht hγ
  rw [Real.mul_rpow (by positivity) hp.le] at he
  rw [Real.rpow_neg (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm]
  exact he

theorem transport_largeCut (hγ : γ ≤ 0) (b : Angular) (ε : ℝ)
    (hd : cosine p' ω = cosine p σ) (hr : speed p ≤ speed p') (hs : speed p' ≤ speed p + 1) :
    largeCut b γ ε (p,σ) ≤ (1+π)^(-γ)*largeCut b γ ε (p',ω) := by
  by_cases hz : largeCut b γ ε (p,σ) = 0
  · rw [hz]
    exact mul_nonneg (by positivity) ((largeCut b γ ε).nonneg _)
  have ht := (largePart_support (cutoff b γ ε) 1).speed_le (z := (p,σ)) hz
  have hp : 0 < speed p := (one_div_pos.mpr pi_pos).trans ht
  rw [largeCut_eq] at hz ⊢
  rw [largeCut_eq b γ ε p' ω]
  split at hz
  · next hx =>
    have h₁ : 1 < deflection (p',ω) := by
      refine hx.1.trans_le ?_
      simp only [deflection,hd]
      exact mul_le_mul_of_nonneg_right hr (arccos_nonneg _)
    have h₂ : 0 ≤ γ ∨ ε ≤ speed p' := hx.2.2.imp_right (fun h => h.trans hr)
    rw [if_pos hx,if_pos ⟨h₁,hd.trans_le hx.2.1,h₂⟩,full_eq hp.ne',
      full_eq (hp.trans_le hr).ne',hd,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (speed_power_transport hγ ht hr hs) (b.nonneg _)
  exact (hz rfl).elim

end FengWangKac.Boltzmann
